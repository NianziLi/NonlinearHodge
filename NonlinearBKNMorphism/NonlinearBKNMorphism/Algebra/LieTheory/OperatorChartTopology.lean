import NonlinearBKNMorphism.Algebra.LieTheory.BracketAutomorphismComponent
import NonlinearBKNMorphism.Geometry.FlatBundles.UniversalCoverFromPaths

/-!
Li–Sheng, Associated bundles, Definition 2.34, line 1051.
Local ball charts supply the hypotheses for the path-class universal
cover. We also establish the countability and separation properties of
the connected group that carries the lifted chart.
-/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff unitInterval
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieGroups.SimplyConnectedIntegration

universe u v

/-- Simple connectedness descends along a continuous retraction. -/
theorem simplyConnectedRetract {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X]
    (i : Y → X) (r : X → Y) (ci : Continuous i) (cr : Continuous r)
    (hr : ∀ y, r (i y) = y) : SimplyConnectedSpace Y := by
  have pc : PathConnectedSpace Y := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    refine ⟨⟨r x⟩,?_⟩
    intro a b
    obtain ⟨p⟩ := PathConnectedSpace.joined (i a) (i b)
    exact ⟨(p.map cr).cast (hr a).symm (hr b).symm⟩
  apply simply_connected_iff_paths_homotopic'.mpr
  refine ⟨pc,?_⟩
  intro a b p q
  have h : (p.map ci).Homotopic (q.map ci) := by
    apply (simply_connected_iff_paths_homotopic'.mp (inferInstance : SimplyConnectedSpace X)).2
  have hm : ((p.map ci).map cr).Homotopic ((q.map ci).map cr) := by
    first | exact h.map (⟨r,cr⟩ : C(X,Y)) | exact h.map cr
  have cast {a b c d : Y} {s t : Path a b} (h : s.Homotopic t)
      (ha : c = a) (hb : d = b) : (s.cast ha hb).Homotopic (t.cast ha hb) := by
    subst c
    subst d
    exact h
  have hc := cast hm (hr a).symm (hr b).symm
  have back (s : Path a b) :
      ((s.map ci).map cr).cast (hr a).symm (hr b).symm = s := by
    ext t
    exact hr (s t)
  rwa [back p,back q] at hc

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem ballChart {X : Type v} [TopologicalSpace X]
    (c : OpenPartialHomeomorph X E) (x : X) (hx : x ∈ c.source)
    (N : Set X) (hn : N ∈ 𝓝 x) :
    ∃ W : Set X, x ∈ W ∧ IsOpen W ∧ W ⊆ N ∧ SimplyConnectedSpace W := by
  have ht := c.map_source hx
  have h : c.target ∩ c.symm ⁻¹' N ∈ 𝓝 (c x) := by
    refine inter_mem (c.open_target.mem_nhds ht) ((c.symm.continuousAt ht) ?_)
    rw [c.left_inv hx]
    exact hn
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  let U := Metric.ball (c x) r
  let W := c.source ∩ c ⁻¹' U
  have hu : c x ∈ U := Metric.mem_ball_self hr
  have ou : IsOpen U := Metric.isOpen_ball
  have ow : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact inter_mem (c.open_source.mem_nhds hy.1) ((c.continuousAt hy.1) (ou.mem_nhds hy.2))
  refine ⟨W,⟨hx,hu⟩,ow,?_,?_⟩
  · intro y hy
    have h : c.symm (c y) ∈ N := (hs hy.2).2
    rwa [c.left_inv hy.1] at h
  · letI : Nonempty U := ⟨⟨c x,hu⟩⟩
    letI : ContractibleSpace U := by
      apply (convex_ball (c x) r).contractibleSpace <;> exact ⟨c x,hu⟩
    let i : W → U := fun y => ⟨c y.val,y.property.2⟩
    have mem (z : U) : c.symm z.val ∈ W := by
      have hz := (hs z.property).1
      refine ⟨c.map_target hz,?_⟩
      change c (c.symm z.val) ∈ U
      rw [c.right_inv hz]
      exact z.property
    let j : U → W := fun z => ⟨c.symm z.val,mem z⟩
    have ci : Continuous i := by
      have h : Continuous (fun y : W => c y.val) :=
        continuous_iff_continuousAt.mpr fun y =>
          (c.continuousAt y.property.1).comp continuous_subtype_val.continuousAt
      exact h.subtype_mk _
    have cj : Continuous j := by
      have h : Continuous (fun z : U => c.symm z.val) :=
        continuous_iff_continuousAt.mpr fun z =>
          (c.symm.continuousAt (hs z.property).1).comp continuous_subtype_val.continuousAt
      exact h.subtype_mk _
    exact simplyConnectedRetract i j ci cj (fun y => Subtype.ext (c.left_inv y.property.1))

/-- Ball neighborhoods for a space locally modeled on a normed complex space. -/
theorem chartLocalTopology {X : Type v} [TopologicalSpace X]
    (charts : ∀ x : X, ∃ c : OpenPartialHomeomorph X E, x ∈ c.source) :
    LocallyPathConnectedSpace X ∧
      ∀ x : X, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ SimplyConnectedSpace U := by
  have small (x : X) (N : Set X) (hn : N ∈ 𝓝 x) :
      ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ U ⊆ N ∧ SimplyConnectedSpace U := by
    obtain ⟨c,hc⟩ := charts x
    exact ballChart c x hc N hn
  constructor
  · have basis (x : X) : (𝓝 x).HasBasis
        (fun U : Set X => U ∈ 𝓝 x ∧ IsPathConnected U) id := by
      constructor
      intro N
      constructor
      · intro hn
        obtain ⟨U,hx,ho,hs,hsc⟩ := small x N hn
        letI : SimplyConnectedSpace U := hsc
        exact ⟨U,⟨ho.mem_nhds hx,isPathConnected_iff_pathConnectedSpace.mpr inferInstance⟩,hs⟩
      · rintro ⟨U,⟨hu,_⟩,hs⟩
        exact mem_of_superset hu hs
    exact ⟨basis⟩
  · intro x
    obtain ⟨U,hx,ho,_,hsc⟩ := small x univ univ_mem
    exact ⟨U,hx,ho,hsc⟩

variable {G : Type v} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- Transport the identity chart by left multiplication. -/
def leftChart (c : OpenPartialHomeomorph G E) (g : G) : OpenPartialHomeomorph G E :=
  (Homeomorph.mulLeft g).symm.toOpenPartialHomeomorph.trans c

theorem leftChartMem (c : OpenPartialHomeomorph G E) (h : (1 : G) ∈ c.source) (g : G) :
    g ∈ (leftChart c g).source := by
  refine ⟨mem_univ _,?_⟩
  change g⁻¹ * g ∈ c.source
  rw [inv_mul_cancel]
  exact h

private theorem closureImageAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} {x : X} {f : X → Y} (hf : ContinuousAt f x)
    (hx : x ∈ closure s) (h : ∀ z ∈ s, f z ∈ t) : f x ∈ closure t := by
  rw [mem_closure_iff_nhds] at hx ⊢
  intro U hu
  obtain ⟨z,hz,hz'⟩ := hx (f ⁻¹' U) (hf hu)
  exact ⟨f z,hz,h z hz'⟩

private theorem countableDense [FiniteDimensional ℂ E] [ConnectedSpace G]
    (c : OpenPartialHomeomorph G E) (h1 : (1 : G) ∈ c.source) :
    ∃ S : Set G, S.Countable ∧ Dense S := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨D,hD,dD⟩ := TopologicalSpace.exists_countable_dense E
  let T := c.symm '' D
  have ct : T.Countable := hD.image _
  let m : G × G → G := fun p => p.1 * p.2
  let R : ℕ → Set G := Nat.rec (motive := fun _ => Set G) {1}
    (fun _ s => m '' (s ×ˢ T))
  have cr (n : ℕ) : (R n).Countable := by
    induction n with
    | zero => exact countable_singleton _
    | succ n ih => exact (ih.prod ct).image m
  let S := ⋃ n, R n
  have cs : S.Countable := countable_iUnion cr
  have one : (1 : G) ∈ closure S :=
    subset_closure (mem_iUnion.mpr ⟨0,show (1 : G) ∈ ({1} : Set G) from rfl⟩)
  have mul (g : G) (hg : g ∈ S) (t : G) (ht : t ∈ T) : g * t ∈ S := by
    obtain ⟨n,hn⟩ := mem_iUnion.mp hg
    exact mem_iUnion.mpr ⟨n+1,⟨(g,t),⟨hn,ht⟩,rfl⟩⟩
  have step (g : G) (hg : g ∈ S) (u : G) (hu : u ∈ c.source) : g * u ∈ closure S := by
    have hc : ContinuousAt (fun z => g * c.symm z) (c u) :=
      continuousAt_const.mul (c.symm.continuousAt (c.map_source hu))
    have he := closureImageAt (t := S) hc (dD (c u))
      (fun z hz => mul g hg _ ⟨z,hz,rfl⟩)
    rwa [c.left_inv hu] at he
  have step' (g : G) (hg : g ∈ closure S) (u : G) (hu : u ∈ c.source) :
      g * u ∈ closure S := by
    have hc : ContinuousAt (fun t : G => t * u) g := continuousAt_id.mul continuousAt_const
    have h := closureImageAt (t := closure S) hc hg (fun t ht => step t ht u hu)
    rwa [closure_closure] at h
  have ho : IsOpen (closure S) := by
    apply isOpen_iff_mem_nhds.mpr
    intro g hg
    have hn : ∀ᶠ x in 𝓝 g, g⁻¹ * x ∈ c.source := by
      have hc : ContinuousAt (fun x : G => g⁻¹ * x) g := continuousAt_const.mul continuousAt_id
      have hg1 : g⁻¹ * g ∈ c.source := by
        rw [inv_mul_cancel]
        exact h1
      exact hc (c.open_source.mem_nhds hg1)
    filter_upwards [hn] with x hx
    simpa only [mul_inv_cancel_left] using step' g hg _ hx
  refine ⟨S,cs,?_⟩
  intro y
  by_contra hy
  obtain ⟨z,_,hz,hz'⟩ := isPreconnected_univ (closure S) (closure S)ᶜ ho
    isClosed_closure.isOpen_compl (fun z _ => Classical.em (z ∈ closure S))
    ⟨1,mem_univ _,one⟩ ⟨y,mem_univ _,hy⟩
  exact hz' hz

/-- A connected group with a finite-dimensional identity chart is Hausdorff
and second countable. -/
theorem chartSeparationAndCountability [FiniteDimensional ℂ E] [ConnectedSpace G]
    (c : OpenPartialHomeomorph G E) (h1 : (1 : G) ∈ c.source) :
    T2Space G ∧ SecondCountableTopology G := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  have t1 : T1Space G := by
    constructor
    intro x
    rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    let e := leftChart c y
    have hey : y ∈ e.source := leftChartMem c h1 y
    by_cases hx : x ∈ e.source
    · have ne : e y ≠ e x := fun h => hy (e.injOn hey hx h)
      have hn : ({e x} : Set E)ᶜ ∈ 𝓝 (e y) :=
        isClosed_singleton.isOpen_compl.mem_nhds ne
      filter_upwards [(e.continuousAt hey) hn] with z hz
      exact fun h => hz (congrArg e h)
    · filter_upwards [e.open_source.mem_nhds hey] with z hz
      intro h
      change z = x at h
      subst z
      exact hx hz
  letI : T1Space G := t1
  refine ⟨inferInstance,?_⟩
  obtain ⟨S,cs,ds⟩ := countableDense c h1
  obtain ⟨B,cb,_,bb⟩ := TopologicalSpace.exists_countable_basis E
  let W := fun U : Set E => c.source ∩ c ⁻¹' U
  let Z := fun p : G × Set E => (fun x => p.1⁻¹ * x) ⁻¹' W p.2
  have ow (U : Set E) (hu : U ∈ B) : IsOpen (W U) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact inter_mem (c.open_source.mem_nhds hx.1)
      ((c.continuousAt hx.1) ((bb.isOpen hu).mem_nhds hx.2))
  have base : (∀ V ∈ Z '' (S ×ˢ B), IsOpen V) ∧
      ∀ (x : G) (U : Set G), x ∈ U → IsOpen U →
        ∃ V ∈ Z '' (S ×ˢ B), x ∈ V ∧ V ⊆ U := by
    constructor
    · rintro _ ⟨⟨g,U⟩,⟨_,hu⟩,rfl⟩
      exact (ow U hu).preimage (continuous_const.mul continuous_id)
    · intro x U h h'
      have hx : x ∈ U := by assumption
      have hu : IsOpen U := by assumption
      have hc : Continuous (fun p : G × G => x * (p.1⁻¹ * p.2)) :=
        continuous_const.mul (continuous_fst.inv.mul continuous_snd)
      have hn : {p : G × G | x * (p.1⁻¹ * p.2) ∈ U} ∈ 𝓝 ((1 : G),(1 : G)) :=
        (hu.preimage hc).mem_nhds (by
          change x * ((1 : G)⁻¹ * 1) ∈ U
          rw [inv_one,one_mul,mul_one]
          exact hx)
      rw [nhds_prod_eq] at hn
      obtain ⟨A,hA,C,hC,hsub⟩ := mem_prod_iff.mp hn
      have ct := c.map_source h1
      have nv : c.target ∩ c.symm ⁻¹' (A ∩ C) ∈ 𝓝 (c 1) := by
        refine inter_mem (c.open_target.mem_nhds ct) ((c.symm.continuousAt ct) ?_)
        rw [c.left_inv h1]
        exact inter_mem hA hC
      obtain ⟨V,hV,hv,hs⟩ := bb.mem_nhds_iff.mp nv
      have wo := ow V hV
      have w1 : (1 : G) ∈ W V := ⟨h1,hv⟩
      have sub (z : G) (hz : z ∈ W V) : z ∈ A ∩ C := by
        have e : c.symm (c z) ∈ A ∩ C := (hs hz.2).2
        rwa [c.left_inv hz.1] at e
      have n : {t : G | t⁻¹ * x ∈ W V} ∈ 𝓝 x := by
        refine (wo.preimage (continuous_inv.mul continuous_const)).mem_nhds ?_
        change x⁻¹ * x ∈ W V
        rw [inv_mul_cancel]
        exact w1
      obtain ⟨t,ht,hts⟩ := mem_closure_iff_nhds.mp (ds x) _ n
      refine ⟨Z (t,V),⟨(t,V),⟨hts,hV⟩,rfl⟩,ht,?_⟩
      intro z hz
      have hz' : x * ((t⁻¹ * x)⁻¹ * (t⁻¹ * z)) ∈ U :=
        hsub (show (t⁻¹ * x,t⁻¹ * z) ∈ A ×ˢ C from ⟨(sub _ ht).1,(sub _ hz).2⟩)
      simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using hz'
  refine ⟨⟨_,(cs.prod cb).image Z,?_⟩⟩
  apply le_antisymm
  · exact le_generateFrom base.1
  · intro U hu
    have eq : U = ⋃₀ {V | V ∈ Z '' (S ×ˢ B) ∧ V ⊆ U} := by
      ext x
      constructor
      · intro hx
        obtain ⟨V,hV,hxV,hVU⟩ := base.2 x U hx hu
        exact Set.mem_sUnion.mpr ⟨V,⟨hV,hVU⟩,hxV⟩
      · intro hx
        obtain ⟨V,hV,hxV⟩ := Set.mem_sUnion.mp hx
        exact hV.2 hxV
    change GenerateOpen (Z '' (S ×ˢ B)) U
    rw [eq]
    apply GenerateOpen.sUnion
    intro V hV
    exact GenerateOpen.basic _ hV.1

end ComplexFiberBundle.Algebra.LieGroups.SimplyConnectedIntegration
end
