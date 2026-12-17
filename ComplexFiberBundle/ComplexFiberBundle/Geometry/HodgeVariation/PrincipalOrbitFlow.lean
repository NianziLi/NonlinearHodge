import ComplexFiberBundle.Geometry.HodgeVariation.SmoothLocalFlowInRealCoordinates
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

variable {E P S G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace P] [T2Space P]
  [TopologicalSpace S] [CompactSpace S]

variable {ι : Type*} 
/-- Smooth principal atlas using one real chart for each open coordinate patch and
its right translates. π is open and its fibers are exactly the orbits. Only the
fixed right translations are needed. -/
structure Atlas (P E S G ι : Type*) [TopologicalSpace P]
    [TopologicalSpace S] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  c : ι → OpenPartialHomeomorph P E
  cover : ∀ p, ∃ i, p ∈ (c i).source
  change : ∀ i j x, x ∈ (c i).target → (c i).symm x ∈ (c j).source →
    ContDiffAt ℝ ∞ ((c j) ∘ (c i).symm) x
  π : P → S
  cπ : Continuous π
  oπ : IsOpenMap π
  sur : Function.Surjective π
  R : G → P → P
  cR : ∀ g, Continuous (R g)
  fibers : ∀ p q, π p = π q ↔ ∃ g, R g p = q
  tr : ι → G → ι
  tr_target : ∀ i g, (c (tr i g)).target = (c i).target
  tr_inv : ∀ i g x, x ∈ (c i).target → (c (tr i g)).symm x = R g ((c i).symm x)

variable (A : Atlas P E S G ι) (X : ι → E → E)
structure Field : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (X i) (A.c i).target
  natural : ∀ i j x, x ∈ (A.c i).target → (A.c i).symm x ∈ (A.c j).source →
    fderiv ℝ ((A.c j) ∘ (A.c i).symm) x (X i x) = X j (A.c j ((A.c i).symm x))
  inv : ∀ i g x, x ∈ (A.c i).target → X (A.tr i g) x = X i x

def Solution (K : Set ℝ) (z : ℝ → P) : Prop :=
  ∀ t ∈ K, ContinuousAt z t ∧ ∀ i, z t ∈ (A.c i).source →
      HasDerivAt ((A.c i) ∘ z) (X i (A.c i (z t))) t

variable {A X} {K : Set ℝ} {z w : ℝ → P}

omit [FiniteDimensional ℝ E] [T2Space P] [CompactSpace S] in
lemma liftSolution (h : Field A X) (i : ι) (y : ℝ → E)
    (hy : ∀ t ∈ K, y t ∈ (A.c i).target ∧ HasDerivAt y (X i (y t)) t) :
    Solution A X K ((A.c i).symm ∘ y) := by
  intro t ht
  have ⟨hty, hd⟩ := hy t ht
  refine ⟨((A.c i).continuousAt_symm hty).comp hd.continuousAt, ?_⟩
  intro j hj
  have H := ((A.change i j (y t) hty hj).differentiableAt (by simp)).hasFDerivAt
  have L := H.comp_hasDerivAt t hd
  rw [h.natural i j (y t) hty hj] at L
  exact L

omit [CompactSpace S] in
lemma uniqueSolution (h : Field A X) (hK : IsOpen K) (hc : IsPreconnected K)
    (hz : Solution A X K z) (hw : Solution A X K w)
    {s : ℝ} (hs : s ∈ K) (he : z s = w s) : EqOn z w K := by
  let U : Set ℝ := {t | t ∈ K ∧ z t = w t}
  let V : Set ℝ := {t | t ∈ K ∧ z t ≠ w t}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro r ⟨hr, hzw⟩
    obtain ⟨i, hi⟩ := A.cover (z r)
    have hiw : w r ∈ (A.c i).source := hzw ▸ hi
    let I := K ∩ (z ⁻¹' (A.c i).source) ∩ (w ⁻¹' (A.c i).source)
    have hI : IsOpen I := by
      apply isOpen_iff_mem_nhds.mpr
      rintro a ⟨⟨ha, haz⟩, haw⟩
      exact inter_mem (inter_mem (hK.mem_nhds ha)
        ((hz a ha).1.preimage_mem_nhds ((A.c i).open_source.mem_nhds haz)))
        ((hw a ha).1.preimage_mem_nhds ((A.c i).open_source.mem_nhds haw))
    have sm : ContDiffOn ℝ ∞ (fun y : ℝ × E => X i y.2) (I ×ˢ (A.c i).target) :=
      (h.smooth i).comp contDiff_snd.contDiffOn fun _ hu => hu.2
    obtain ⟨a,b,D,ψ,hab,_,hx,sub,_,sol⟩ :=
      NzLean.HolomorphicConnections.smoothLocalOdeEvolution (I ×ˢ (A.c i).target)
        (hI.prod (A.c i).open_target) _ sm r (A.c i (z r))
          ⟨⟨⟨hr,hi⟩,hiw⟩,(A.c i).map_source hi⟩
    have hsub : Ioo a b ⊆ I := fun t ht => (sub (a := (t, A.c i (z r))) ⟨ht,hx⟩).1
    have uniq := (sol r hab (A.c i (z r)) hx).2.2
    have ez := uniq ((A.c i) ∘ z) rfl (by
      intro t ht
      have ⟨⟨htK,htz⟩,htw⟩ := hsub ht
      exact ⟨⟨hsub ht,(A.c i).map_source htz⟩,(hz t htK).2 i htz⟩)
    have ew := uniq ((A.c i) ∘ w) (congrArg (A.c i) hzw.symm) (by
      intro t ht
      have ⟨⟨htK,htz⟩,htw⟩ := hsub ht
      exact ⟨⟨hsub ht,(A.c i).map_source htw⟩,(hw t htK).2 i htw⟩)
    refine mem_of_superset (isOpen_Ioo.mem_nhds hab) ?_
    intro t ht
    have ⟨⟨htK,htz⟩,htw⟩ := hsub ht
    exact ⟨htK,(A.c i).injOn htz htw ((ez ht).trans (ew ht).symm)⟩
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro r ⟨hr, hzw⟩
    have hevent : ∀ᶠ q : P × P in 𝓝 (z r,w r), q.1 ≠ q.2 :=
      (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hzw
    exact inter_mem (hK.mem_nhds hr)
      (((hz r hr).1.prodMk_nhds (hw r hr).1).eventually hevent)
  intro t ht
  by_contra hne
  have hcov : K ⊆ U ∪ V := fun r hr => (eq_or_ne (z r) (w r)).imp
    (fun h' => ⟨hr,h'⟩) (fun h' => ⟨hr,h'⟩)
  obtain ⟨r,_,hu,hv⟩ := hc U V hU hV hcov ⟨s,hs,hs,he⟩ ⟨t,ht,ht,hne⟩
  exact hv.2 hu.2

variable (A X) in
structure Patch (r : ℝ) (i : ι) (D : Set E) (F : ℝ × E → E) : Prop where
  op : IsOpen D
  sub : D ⊆ (A.c i).target
  val : MapsTo F (Ioo (-r) r ×ˢ D) (A.c i).target
  sm : ContDiffOn ℝ ∞ F (Ioo (-r) r ×ˢ D)
  init : ∀ x ∈ D, F (0,x) = x
  ode : ∀ x ∈ D, ∀ t ∈ Ioo (-r) r, HasDerivAt (fun u : ℝ => F (u,x)) (X i (F (t,x))) t

omit [T2Space P] [CompactSpace S] in
lemma localPatch (h : Field A X) (p : P) :
    ∃ r i D F, 0 < r ∧ p ∈ (A.c i).source ∧ A.c i p ∈ D ∧
        Patch A X r i D F := by
  obtain ⟨i,hi⟩ := A.cover p
  obtain ⟨r,D,F,hr,hop,hx,hsub,hval,hsm,hs⟩ := exists_smooth_autonomous_local_flow
    _ (A.c i).open_target _ (h.smooth i) _ ((A.c i).map_source hi)
  exact ⟨r,i,D,F,hr,hi,hx,hop,hsub,hval,hsm,fun x hx => (hs x hx).1,
    fun x hx => (hs x hx).2.1⟩

omit [TopologicalSpace P] [T2Space P] in
lemma positiveLower (d : P → ℝ) (hd : ∀ p, 0 < d p) (s : Finset P) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ s, r ≤ d p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert p s _ ih =>
    obtain ⟨r,hr,hs⟩ := ih
    refine ⟨min r (d p),lt_min hr (hd p),?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hs q hq)

lemma uniformPatches (h : Field A X) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : P, ∃ i D F, p ∈ (A.c i).source ∧ A.c i p ∈ D ∧
        Patch A X r i D F := by
  choose d i D F hd hi hx hp using localPatch h
  let U := fun p => (A.c (i p)).source ∩ (A.c (i p)) ⁻¹' D p
  have ho : ∀ p, IsOpen (A.π '' U p) := fun p =>
    A.oπ _ ((A.c (i p)).isOpen_inter_preimage (hp p).op)
  have cov : univ ⊆ ⋃ p, A.π '' U p := by
    intro x _
    obtain ⟨p,rfl⟩ := A.sur x
    exact mem_iUnion.mpr ⟨p,p,⟨hi p,hx p⟩,rfl⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ ho cov
  obtain ⟨r,hr,hle⟩ := positiveLower d hd s
  refine ⟨r,hr,?_⟩
  intro p
  obtain ⟨q,hq,hq'⟩ := mem_iUnion₂.mp (hs (mem_univ (A.π p)))
  obtain ⟨y,⟨hy,hyD⟩,he⟩ := hq'
  obtain ⟨g,rfl⟩ := (A.fibers y p).mp he
  have yy := (A.c (i q)).map_source hy
  have hy' : A.c (i q) y ∈ (A.c (A.tr (i q) g)).target := by rwa [A.tr_target]
  have eq : (A.c (A.tr (i q) g)).symm (A.c (i q) y) = A.R g y := by
    rw [A.tr_inv _ _ _ yy, (A.c (i q)).left_inv hy]
  have htime : Ioo (-r) r ⊆ Ioo (-(d q)) (d q) :=
    Ioo_subset_Ioo (neg_le_neg (hle q hq)) (hle q hq)
  have sub : Ioo (-r) r ×ˢ D q ⊆ Ioo (-(d q)) (d q) ×ˢ D q :=
    fun _ hs' => ⟨htime hs'.1,hs'.2⟩
  refine ⟨A.tr (i q) g,D q,F q,?_,?_,(hp q).op,?_,?_,(hp q).sm.mono sub,
    (hp q).init,?_⟩
  · rw [← eq]; exact (A.c _).map_target hy'
  · rw [← eq,(A.c _).right_inv hy']; exact hyD
  · rw [A.tr_target]; exact (hp q).sub
  · rw [A.tr_target]; exact (hp q).val.mono_left sub
  · intro x hx' t ht
    rw [h.inv _ _ _ ((hp q).val (show (t,x) ∈ _ from ⟨htime ht,hx'⟩))]
    exact (hp q).ode x hx' t (htime ht)

omit [FiniteDimensional ℝ E] [T2Space P] [CompactSpace S] in
lemma translatedSolution (h : Field A X) (hh : Solution A X K z) (g : G) :
    Solution A X K (A.R g ∘ z) := by
  intro t ht
  obtain ⟨i,hi⟩ := A.cover (z t)
  have hd := (hh t ht).2 i hi
  let j := A.tr i g
  have eq : ∀ᶠ s in 𝓝 t, (A.c j).symm (A.c i (z s)) = A.R g (z s) := by
    filter_upwards [(hh t ht).1.preimage_mem_nhds ((A.c i).open_source.mem_nhds hi)]
      with s hs
    exact (A.tr_inv i g _ ((A.c i).map_source hs)).trans (congrArg _ ((A.c i).left_inv hs))
  have hy : A.c i (z t) ∈ (A.c j).target := by
    dsimp [j]; rw [A.tr_target]; exact (A.c i).map_source hi
  refine ⟨(A.cR g).continuousAt.comp (hh t ht).1,?_⟩
  intro k hk
  have hzk : (A.c j).symm (A.c i (z t)) ∈ (A.c k).source := by
    rw [eq.self_of_nhds]; exact hk
  have l := ((A.change j k _ hy hzk).differentiableAt (by simp)).hasFDerivAt
  rw [← h.inv i g _ ((A.c i).map_source hi)] at hd
  have m := l.comp_hasDerivAt t hd
  rw [h.natural j k _ hy hzk,eq.self_of_nhds] at m
  apply m.congr_of_eventuallyEq
  filter_upwards [eq] with s hs
  exact congrArg (A.c k) hs.symm

variable (A X) in
/-- A flow of bundle automorphisms on an open symmetric interval. The chart
formulas describe smoothness jointly in time and space. Smoothness downstairs
is expressed in the quotient smooth structure: in local submersion coordinates
of π both the source and target are tested after precomposition with π.
Composing with a smooth local section gives the usual chart criterion. -/
structure BundleFlow (r : ℝ) (ψ : ℝ → P → P) (φ : ℝ → S → S) : Prop where
  pos : 0 < r
  init : ∀ p, ψ 0 p = p
  solves : ∀ p, Solution A X (Ioo (-r) r) (fun t => ψ t p)
  action : ∀ t ∈ Ioo (-r) r, ∀ g p, ψ t (A.R g p) = A.R g (ψ t p)
  law : ∀ t ∈ Ioo (-r) r, ∀ u ∈ Ioo (-r) r, u+t ∈ Ioo (-r) r →
    ∀ p, ψ u (ψ t p) = ψ (u+t) p
  inverse : ∀ t ∈ Ioo (-r) r, ∀ p, ψ (-t) (ψ t p) = p
  descends : ∀ t ∈ Ioo (-r) r, ∀ p, A.π (ψ t p) = φ t (A.π p)
  baseInit : ∀ s, φ 0 s = s
  baseInverse : ∀ t ∈ Ioo (-r) r, ∀ s, φ (-t) (φ t s) = s
  smooth : ∀ p, ∃ i D F, p ∈ (A.c i).source ∧ A.c i p ∈ D ∧ Patch A X r i D F ∧
    ∀ t ∈ Ioo (-r) r, ∀ x ∈ D,
      ψ t ((A.c i).symm x) = (A.c i).symm (F (t,x)) ∧
      φ t (A.π ((A.c i).symm x)) = A.π ((A.c i).symm (F (t,x)))

lemma shifts (h : Field A X) {r : ℝ} (hr : 0 < r)
    (ψ : ℝ → P → P) (ini : ∀ p, ψ 0 p = p)
    (sol : ∀ p, Solution A X (Ioo (-r) r) (fun t => ψ t p))
    (t : ℝ) (ht : t ∈ Ioo (-r) r) (u : ℝ) (hu : u ∈ Ioo (-r) r)
    (hut : u+t ∈ Ioo (-r) r) (p : P) : ψ u (ψ t p) = ψ (u+t) p := by
  let K := Ioo (-r) r ∩ Ioo (-r-t) (r-t)
  have add : ∀ v ∈ K, v+t ∈ Ioo (-r) r :=
    fun v hv => ⟨sub_lt_iff_lt_add.mp hv.2.1,lt_sub_iff_add_lt.mp hv.2.2⟩
  have hc : IsPreconnected K := by
    rw [show K = Ioo (max (-r) (-r-t)) (min r (r-t)) from Ioo_inter_Ioo]
    exact isPreconnected_Ioo
  have h0 : (0 : ℝ) ∈ K := by
    refine ⟨⟨neg_lt_zero.mpr hr,hr⟩,sub_neg.mpr ht.1,sub_pos.mpr ht.2⟩
  have hs : Solution A X K (fun v => ψ (v+t) p) := by
    intro v hv
    have s := sol p (v+t) (add v hv)
    have d : HasDerivAt (fun a : ℝ => a+t) 1 v := (hasDerivAt_id' v).add_const t
    refine ⟨s.1.comp (f := fun a : ℝ => a+t) d.continuousAt,?_⟩
    intro i hi
    have e := (s.2 i hi).scomp v d
    rw [one_smul] at e
    exact e
  have he : ψ 0 (ψ t p) = ψ (0+t) p := by rw [ini,zero_add]
  exact uniqueSolution h (isOpen_Ioo.inter isOpen_Ioo) hc
    (z := fun v => ψ v (ψ t p)) (fun v hv => sol _ v hv.1) hs h0 he
    (show u ∈ K from ⟨hu,sub_lt_iff_lt_add.mpr hut.1,lt_sub_iff_add_lt.mpr hut.2⟩)

lemma opposite {r t : ℝ} (ht : t ∈ Ioo (-r) r) : -t ∈ Ioo (-r) r :=
  ⟨neg_lt_neg ht.2,neg_lt.mp ht.1⟩

theorem bundleFlow (h : Field A X) :
    ∃ r ψ φ, BundleFlow A X r ψ φ := by
  obtain ⟨r,hr,hp⟩ := uniformPatches h
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
  have ex : ∀ p : P, ∃ z : ℝ → P, z 0 = p ∧ Solution A X (Ioo (-r) r) z := by
    intro p
    obtain ⟨i,D,F,hi,hx,H⟩ := hp p
    refine ⟨(A.c i).symm ∘ (fun u => F (u,A.c i p)),?_,liftSolution h i _ ?_⟩
    · simp only [Function.comp_apply,H.init _ hx,(A.c i).left_inv hi]
    · exact fun t ht => ⟨H.val (show (t,A.c i p) ∈ _ from ⟨ht,hx⟩), H.ode _ hx t ht⟩
  choose curves ini sol using ex
  let ψ := fun t p => curves p t
  have law := shifts h hr ψ ini sol
  have equiv : ∀ t ∈ Ioo (-r) r, ∀ g p, ψ t (A.R g p) = A.R g (ψ t p) := by
    intro t ht g p
    exact uniqueSolution h isOpen_Ioo isPreconnected_Ioo (sol (A.R g p))
      (translatedSolution h (sol p) g) h0 (by simp only [Function.comp_apply,ini]) ht
  have inv : ∀ t ∈ Ioo (-r) r, ∀ p, ψ (-t) (ψ t p) = p := by
    intro t ht p
    have eq := law t ht (-t) (opposite ht) (by rwa [neg_add_cancel]) p
    rw [neg_add_cancel] at eq
    exact eq.trans (ini p)
  choose lift sec using A.sur
  let φ := fun t s => A.π (ψ t (lift s))
  have desc : ∀ t ∈ Ioo (-r) r, ∀ p, A.π (ψ t p) = φ t (A.π p) := by
    intro t ht p
    obtain ⟨g,hg⟩ := (A.fibers _ _).mp (sec (A.π p))
    symm
    apply (A.fibers _ _).mpr
    exact ⟨g, (equiv t ht g (lift (A.π p))).symm.trans (congrArg _ hg)⟩
  refine ⟨r,ψ,φ,hr,ini,sol,equiv,law,inv,desc,?_,?_,?_⟩
  · intro s; exact (congrArg A.π (ini (lift s))).trans (sec s)
  · intro t ht s
    obtain ⟨p,rfl⟩ := A.sur s
    rw [← desc t ht,← desc (-t) (opposite ht),inv t ht]
  · intro p
    obtain ⟨i,D,F,hi,hx,H⟩ := hp p
    refine ⟨i,D,F,hi,hx,H,?_⟩
    intro t ht x hx'
    have hf := liftSolution (K := Ioo (-r) r) h i (fun u => F (u,x))
      (fun u hu => ⟨H.val (show (u,x) ∈ _ from ⟨hu,hx'⟩), H.ode _ hx' u hu⟩)
    have he : ψ t ((A.c i).symm x) = (A.c i).symm (F (t,x)) :=
      uniqueSolution h isOpen_Ioo isPreconnected_Ioo (sol _) hf h0
        (by simp only [Function.comp_apply,H.init _ hx',ini]) ht
    exact ⟨he, (desc t ht _).symm.trans (congrArg A.π he)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
