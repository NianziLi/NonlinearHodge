import NonlinearBKNMorphism.Geometry.KahlerFibrations.SmoothHolomorphicOde
import NonlinearBKNMorphism.Geometry.KahlerFibrations.SmoothIsotopy
import NonlinearBKNMorphism.Geometry.ParallelTransport.ChartEvolution
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexRegularity
noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.Mabuchi
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open ComplexFiberBundle.Geometry.ParallelTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

variable {V : E → ℝ → Patch n Y → Coord n → Coord n} {D : Set (E × ℝ)}
  {U : Set E} {b : E}

local notation "J" => Icc (0 : ℝ) 1

private def Evolution (U : Set E) (V : E → ℝ → Patch n Y → Coord n → Coord n) : Prop :=
  ∀ (c : Patch n Y) {b : E}, b ∈ U → ∀ {r : ℝ}, r ∈ J → ∀ {x : Coord n}, x ∈ c.dom →
    ∃ (K : Set ℝ) (B : Set (E × Coord n)) (A : ℝ → E → ℝ → Coord n → Coord n),
      IsOpen K ∧ Convex ℝ K ∧ r ∈ K ∧ IsOpen B ∧ (b,x) ∈ B ∧
      ∀ s ∈ K ∩ J, ∀ t ∈ K ∩ J, ∀ q : E, ∀ z : Coord n, (q,z) ∈ B → q ∈ U →
      A s q s z = z ∧ A s q t z ∈ c.dom ∧
      HasDerivAt (fun u => A s q u z) (V q t c (A s q t z)) t ∧
      ContDiffAt ℝ ∞ (fun p : (E × ℝ) × Coord n => A s p.1.1 p.1.2 p.2) ((q,t),z) ∧
      DifferentiableAt ℂ (A s q t) z

private def Sol (V : E → ℝ → Patch n Y → Coord n → Coord n) (b : E)
    (K : Set ℝ) (z : ℝ → Y) : Prop :=
  ∀ t ∈ K ∩ J, ContinuousWithinAt z J t ∧ ∀ d : Patch n Y, z t ∈ chartSet d →
    HasDerivWithinAt (fun s => reader d (z s)) (V b t d (reader d (z t))) J t

private def localChart (c : Patch n Y) : OpenPartialHomeomorph Y (Coord n) where
  toFun := reader c
  invFun := c.param
  source := chartSet c
  target := c.dom
  map_source' _ h := (readSpec c h).1
  map_target' z hz := ⟨z,hz,rfl⟩
  left_inv' _ h := (readSpec c h).2.1
  right_inv' z h := (Classical.choose_spec (patchInverse c)).1 z h
  open_source := c.openImage
  open_target := c.openDom
  continuousOn_toFun _ h := (readSpec c h).2.2.continuousAt.continuousWithinAt
  continuousOn_invFun z h := (c.hol z h).continuousAt.continuousWithinAt

private lemma switch_smooth (c d : Patch n Y) {x : Coord n}
    (hx : x ∈ c.dom) (hd : c.param x ∈ chartSet d) :
    ContDiffAt ℝ ∞ (reader d ∘ c.param) x := by
  apply contDiffAt_of_eventually_differentiableAt
  filter_upwards [c.openDom.mem_nhds hx, (c.hol x hx).continuousAt
    (d.openImage.mem_nhds hd)] with y hy he
  exact mdifferentiableAt_iff_differentiableAt.mp ((readSpec d he).2.2.comp _ (c.hol _ hy))

private lemma chart_sol (hv : SmoothHolomorphicField U D V) (hb : b ∈ U)
    (c : Patch n Y) {K : Set ℝ} {z : ℝ → Coord n}
    (h : ∀ t ∈ K ∩ J, z t ∈ c.dom ∧ HasDerivAt z (V b t c (z t)) t) :
    Sol V b K (c.param ∘ z) := by
  intro t ht
  obtain ⟨htz,hzt⟩ := h t ht
  have hp := (c.hol _ htz).continuousAt
  refine ⟨(hp.comp hzt.continuousAt).continuousWithinAt,?_⟩
  intro d hd
  let g := reader d ∘ c.param
  have hg : DifferentiableAt ℂ g (z t) := mdifferentiableAt_iff_differentiableAt.mp
    ((readSpec d (show c.param (z t) ∈ chartSet d from hd)).2.2.comp (z t) (c.hol _ htz))
  have he : ∀ᶠ x in 𝓝 (z t), c.param x = d.param (g x) := by
    filter_upwards [hp (d.openImage.mem_nhds hd)] with x hx
    exact (readSpec d hx).2.1.symm
  have h₁ := (hg.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hzt
  rw [hv.law b hb t ht.2 c d _ g htz (readSpec d hd).1 hg he] at h₁
  exact h₁.hasDerivWithinAt

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) 1 Y]

private lemma has_chart (y : Y) : ∃ c : Patch n Y, y ∈ chartSet c := by
  obtain ⟨c,z,hz,e⟩ := patch_cover (n := n) y
  exact ⟨c,z,hz,e⟩

variable [T2Space Y]

private lemma trajectory_unique (hv : SmoothHolomorphicField U D V) (hb : b ∈ U)
    {K : Set ℝ} (hK : Convex ℝ K) {f g : ℝ → Y} (hf : Sol V b K f) (hg : Sol V b K g)
    {s : ℝ} (hs : s ∈ K ∩ J) (he : f s = g s) :
    EqOn f g (K ∩ J) := by
  have hj := hK.inter (convex_Icc (0 : ℝ) 1)
  apply propagateOnInterval hj.isPreconnected (fun t => f t = g t) _ hs he
  intro p hp
  have hfp := (hf p hp).1.mono (show K ∩ J ⊆ J from inter_subset_right)
  have hgp := (hg p hp).1.mono (show K ∩ J ⊆ J from inter_subset_right)
  by_cases ep : f p = g p
  · obtain ⟨c,hc⟩ := has_chart (n := n) (f p)
    let e := localChart c
    let R := {t : ℝ | (b,t) ∈ D}
    have hop : IsOpen R := hv.openD.preimage (continuous_const.prodMk continuous_id)
    have hd : p ∈ R := hv.sub ⟨hb,hp.2⟩
    let F := fun q : ℝ × Coord n => V b q.1 c q.2
    have hF : ContDiffOn ℝ ∞ F (R ×ˢ e.target) := by
      exact (hv.smooth c).comp (f := fun q : ℝ × Coord n => ((b,q.1),q.2))
        ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn
        (fun _ hq => ⟨hq.1,hq.2⟩)
    obtain ⟨I,B,A,hi,hpI,cv,_,_,hB,_,eq⟩ := localChartEvolution e R hop F hF p hd (f p) hc
    have hL : Convex ℝ (I ∩ (K ∩ J)) := cv.inter hj
    have hpL : p ∈ I ∩ (K ∩ J) := ⟨hpI,hp⟩
    have agree (z : ℝ → Y) (hz : Sol V b K z) (hzp : z p = f p) :=
      eq _ hL inter_subset_left z
        (fun t ht => ((hz t ht.2).1.mono (fun _ h => h.2.2)))
        (fun t ht h => ((hz t ht.2).2 c h).mono (fun _ h => h.2.2))
        p hpL (by rw [hzp]; exact hc) (by rw [hzp]; exact hB)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hi.mem_nhds hpI),
      self_mem_nhdsWithin] with t ht ht'
    obtain ⟨hm,hf'⟩ := agree f hf rfl t ⟨ht,ht'⟩
    obtain ⟨hn,hg'⟩ := agree g hg ep.symm t ⟨ht,ht'⟩
    exact iff_of_true ep (e.injOn hm hn (by rw [hf',hg',ep]))
  · obtain ⟨O,P,hO,hP,h₁,h₂,hdis⟩ := t2_separation ep
    filter_upwards [hfp (hO.mem_nhds h₁), hgp (hP.mem_nhds h₂)] with t ht hu
    exact iff_of_false ep (fun e => Set.disjoint_left.mp hdis (e ▸ ht) hu)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) 1 Y] [T2Space Y] in
private lemma Sol.restrict {K L : Set ℝ} {f : ℝ → Y} (h : Sol V b K f) (sub : L ⊆ K) :
    Sol V b L f := fun t ht => h t ⟨sub ht.1,ht.2⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) 1 Y] [T2Space Y] in
private lemma Sol.copy {K : Set ℝ} {f g : ℝ → Y} (op : IsOpen K)
    (h : Sol V b K f) (eq : EqOn g f (K ∩ J)) : Sol V b K g := by
  intro t ht
  have he : g =ᶠ[𝓝[J] t] f := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (op.mem_nhds ht.1),
      self_mem_nhdsWithin] with s hs hj
    exact eq ⟨hs,hj⟩
  refine ⟨(h t ht).1.congr_of_eventuallyEq he (eq ht),?_⟩
  intro d hd
  rw [eq ht] at hd ⊢
  exact ((h t ht).2 d hd).congr_of_eventuallyEq
    (he.mono fun _ ha => congrArg (reader d) ha) (congrArg (reader d) (eq ht))

private lemma glue_sol (hv : SmoothHolomorphicField U D V) (hb : b ∈ U)
    {K L : Set ℝ} (ok : IsOpen K) (hk : Convex ℝ K) (ol : IsOpen L) (hl : Convex ℝ L)
    {f g : ℝ → Y} (hf : Sol V b K f) (hg : Sol V b L g)
    {r : ℝ} (hr : r ∈ J) (hrk : r ∈ K) (hrl : r ∈ L) (he : f r = g r) :
    Convex ℝ (K ∪ L) ∧ ∃ h : ℝ → Y, Sol V b (K ∪ L) h ∧ EqOn h f (K ∩ J) := by
  classical
  let h : ℝ → Y := fun t => if t ∈ K then f t else g t
  have eq := trajectory_unique hv hb (hk.inter hl)
    (hf.restrict inter_subset_left) (hg.restrict inter_subset_right)
    (s := r) ⟨⟨hrk,hrl⟩,hr⟩ he
  have ef : EqOn h f (K ∩ J) := fun _ ht => ite_eq_left ht.1
  have eg : EqOn h g (L ∩ J) := by
    intro t ht
    by_cases ht' : t ∈ K
    · exact (ite_eq_left ht').trans (eq ⟨⟨ht',ht.1⟩,ht.2⟩)
    · exact ite_eq_right ht'
  refine ⟨(IsPreconnected.union _ hrk hrl hk.isPreconnected hl.isPreconnected).convex,
    h,?_,ef⟩
  intro t ht
  rcases ht.1 with ht' | ht'
  · exact Sol.copy ok hf ef t ⟨ht',ht.2⟩
  · exact Sol.copy ol hg eg t ⟨ht',ht.2⟩

variable [CompactSpace Y]

omit [T2Space Y] in
/-- A single neighborhood of a time works for every starting point of the
compact fiber, including starts at a nearby time. -/
private lemma local_window (hv : SmoothHolomorphicField U D V) (ev : Evolution U V)
    (hb : b ∈ U) {r : ℝ} (hr : r ∈ J) :
    ∀ᶠ t in 𝓝[J] r, ∀ y : Y, ∃ K : Set ℝ, IsOpen K ∧ Convex ℝ K ∧ r ∈ K ∧ t ∈ K ∧
      ∀ s ∈ K ∩ J, ∃ f : ℝ → Y, Sol V b K f ∧ f s = y := by
  apply Eventually.filter_mono nhdsWithin_le_nhds
  suffices he : ∀ᶠ t in 𝓝 r, ∀ y ∈ (univ : Set Y),
      ∃ K : Set ℝ, IsOpen K ∧ Convex ℝ K ∧ r ∈ K ∧ t ∈ K ∧
        ∀ s ∈ K ∩ J, ∃ f : ℝ → Y, Sol V b K f ∧ f s = y from
    he.mono fun _ ht y => ht y (mem_univ _)
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro y _
  obtain ⟨c,hy⟩ := has_chart (n := n) y
  obtain ⟨K,B,A,ko,ck,kr,bo,bx,ha⟩ := ev c hb hr (readSpec c hy).1
  have hc : ContinuousAt (fun p : ℝ × Y => (b,reader c p.2)) (r,y) :=
    continuousAt_const.prodMk ((readSpec c hy).2.2.continuousAt.comp continuousAt_snd)
  filter_upwards [hc (bo.mem_nhds bx), continuousAt_fst (ko.mem_nhds kr),
    continuousAt_snd (c.openImage.mem_nhds hy)] with p hp ht hy'
  refine ⟨K,ko,ck,kr,ht,?_⟩
  intro s hs
  let z := fun t => A s b t (reader c p.2)
  refine ⟨c.param ∘ z,chart_sol hv hb c ?_,?_⟩
  · intro t ht
    have h := ha s hs t ht _ _ hp hb
    exact ⟨h.2.1,h.2.2.1⟩
  · exact (congrArg c.param (ha s hs s hs _ _ hp hb).1).trans (readSpec c hy').2.1

/-- Continue in both time directions. The connecting interval can be enlarged
at either end, and uniqueness glues two such extensions. -/
private lemma complete_curve (hv : SmoothHolomorphicField U D V) (ev : Evolution U V)
    (hb : b ∈ U) {s : ℝ} (hs : s ∈ J) (y : Y) :
    ∃ f : ℝ → Y, Sol V b univ f ∧ f s = y := by
  let reach := fun r : ℝ => ∃ K : Set ℝ, IsOpen K ∧ Convex ℝ K ∧ s ∈ K ∧ r ∈ K ∧
    ∃ f : ℝ → Y, Sol V b K f ∧ f s = y
  have start : reach s := by
    obtain ⟨K,ok,hk,ks,_,h⟩ := (local_window hv ev hb hs).self_of_nhdsWithin hs y
    exact ⟨K,ok,hk,ks,ks,h s ⟨ks,hs⟩⟩
  have reach_all : ∀ r ∈ J, reach r := by
    apply propagateOnInterval (convex_Icc (0 : ℝ) 1).isPreconnected reach _ hs start
    intro r hr
    filter_upwards [local_window hv ev hb hr,self_mem_nhdsWithin] with t ht hj
    have extend (a u : ℝ) (ha : a ∈ J) (h : reach a)
        (step : ∀ y : Y, ∃ L : Set ℝ, IsOpen L ∧ Convex ℝ L ∧ a ∈ L ∧ u ∈ L ∧
          ∀ v ∈ L ∩ J, ∃ g : ℝ → Y, Sol V b L g ∧ g v = y) : reach u := by
      obtain ⟨K,ok,hk,ks,ka,f,hf,fs⟩ := h
      obtain ⟨L,ol,hl,la,lu,hg⟩ := step (f a)
      obtain ⟨g,hg,eg⟩ := hg a ⟨la,ha⟩
      obtain ⟨cv,z,hz,ez⟩ := glue_sol hv hb ok hk ol hl hf hg ha ka la eg.symm
      exact ⟨K ∪ L,ok.union ol,cv,Or.inl ks,Or.inr lu,z,hz,(ez ⟨ks,hs⟩).trans fs⟩
    exact ⟨fun h => extend r t hr h ht, fun h => extend t r hj h (fun y => by
      obtain ⟨K,o,c,h₁,h₂,ex⟩ := ht y
      exact ⟨K,o,c,h₂,h₁,ex⟩)⟩
  obtain ⟨K,ok,hk,ks,k0,f,hf,fs⟩ := reach_all 0 ⟨le_rfl,zero_le_one⟩
  obtain ⟨L,ol,hl,ls,l1,g,hg,gs⟩ := reach_all 1 ⟨zero_le_one,le_rfl⟩
  obtain ⟨cv,z,hz,ez⟩ := glue_sol hv hb ok hk ol hl hf hg hs ks ls (fs.trans gs.symm)
  have sub : J ⊆ K ∪ L := cv.ordConnected.out (Or.inl k0) (Or.inr l1)
  exact ⟨z,fun t ht => hz t ⟨sub ht.2,ht.2⟩,(ez ⟨ks,hs⟩).trans fs⟩

private def Fixed (f : E → Coord n → ℝ → Y) (b : E) (x : Coord n) (t : ℝ) : Prop :=
  ContinuousAt (fun q : E × Coord n => f q.1 q.2 t) (b,x) ∧
    ∀ c : Patch n Y, f b x t ∈ chartSet c →
      ContDiffAt ℝ ∞ (fun q : E × Coord n => reader c (f q.1 q.2 t)) (b,x) ∧
      DifferentiableAt ℂ (fun z => reader c (f b z t)) x

private def Represented (f : E → Coord n → ℝ → Y) (b : E) (x : Coord n) (t : ℝ) : Prop :=
  ∃ (c : Patch n Y) (G : (E × ℝ) × Coord n → Coord n),
    G ((b,t),x) ∈ c.dom ∧ ContDiffAt ℝ ∞ G ((b,t),x) ∧
    DifferentiableAt ℂ (fun z => G ((b,t),z)) x ∧
    (∀ᶠ p in 𝓝 ((b,t),x), p.1.2 ∈ J → f p.1.1 p.2 p.1.2 = c.param (G p))

omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) 1 Y] [T2Space Y] [CompactSpace Y] in
private lemma Represented.fixed {f : E → Coord n → ℝ → Y} {x : Coord n} {t : ℝ}
    (h : Represented f b x t) (ht : t ∈ J) : Fixed f b x t := by
  obtain ⟨c,G,hx,hs,hh,he⟩ := h
  let R := fun q : E × Coord n => ((q.1,t),q.2)
  have hR : ContDiffAt ℝ ∞ R (b,x) :=
    (contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd
  have eq : (fun q : E × Coord n => f q.1 q.2 t) =ᶠ[𝓝 (b,x)] c.param ∘ G ∘ R := by
    filter_upwards [hR.continuousAt.tendsto.eventually he] with q hq
    exact hq ht
  refine ⟨((c.hol _ hx).continuousAt.comp (f := G ∘ R) (hs.comp (f := R) (b,x) hR).continuousAt).congr_of_eventuallyEq eq,?_⟩
  intro d hd
  have hd' : c.param (G ((b,t),x)) ∈ chartSet d := (he.self_of_nhds ht) ▸ hd
  have h₁ := switch_smooth c d hx hd'
  have h₂ : DifferentiableAt ℂ (reader d ∘ c.param) (G ((b,t),x)) :=
    mdifferentiableAt_iff_differentiableAt.mp ((readSpec d hd').2.2.comp _ (c.hol _ hx))
  refine ⟨(h₁.comp (f := G ∘ R) (b,x) (hs.comp (f := R) (b,x) hR)).congr_of_eventuallyEq
    (eq.mono fun _ h => congrArg (reader d) h), (h₂.comp x hh).congr_of_eventuallyEq ?_⟩
  have hp : ContinuousAt (fun z : Coord n => (b,z)) x := continuousAt_const.prodMk continuousAt_id
  filter_upwards [hp.tendsto.eventually eq] with z hz
  exact congrArg (reader d) hz

omit [CompactSpace Y] in
private lemma local_repr (hv : SmoothHolomorphicField U D V) (ev : Evolution U V)
    (hb : b ∈ U) {f : E → Coord n → ℝ → Y}
    (hf : ∀ q ∈ U, ∀ z, Sol V q univ (f q z)) (x : Coord n) {r : ℝ} (hr : r ∈ J) :
    ∀ᶠ t in 𝓝[J] r,
      (Fixed f b x r → Represented f b x t) ∧ (Fixed f b x t → Represented f b x r) := by
  obtain ⟨c,hy⟩ := has_chart (n := n) (f b x r)
  obtain ⟨K,B,A,ko,ck,kr,bo,bx,ha⟩ := ev c hb hr (readSpec c hy).1
  let Ready (t : ℝ) := t ∈ K ∩ J ∧ f b x t ∈ chartSet c ∧ (b,reader c (f b x t)) ∈ B
  have h₀ : Ready r := ⟨⟨kr,hr⟩,hy,bx⟩
  have near : ∀ᶠ t in 𝓝[J] r, Ready t := by
    have lim := (hf b hb x r ⟨mem_univ _,hr⟩).1
    have hc : ContinuousWithinAt (fun t => (b,reader c (f b x t))) J r :=
      continuousWithinAt_const.prodMk ((readSpec c hy).2.2.continuousAt.comp_continuousWithinAt lim)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ko.mem_nhds kr),self_mem_nhdsWithin,
      lim (c.openImage.mem_nhds hy),hc (bo.mem_nhds bx)] with t ht hj hm hn
    exact ⟨⟨ht,hj⟩,hm,hn⟩
  have step (s t : ℝ) (hs : Ready s) (ht : Ready t)
      (h : Fixed f b x s) : Represented f b x t := by
    let R := fun q : E × Coord n => reader c (f q.1 q.2 s)
    let Q := fun p : (E × ℝ) × Coord n => (p.1.1,p.2)
    let G := fun p : (E × ℝ) × Coord n => A s p.1.1 p.1.2 (R (Q p))
    have hR : ContDiffAt ℝ ∞ R (b,x) := (h.2 c hs.2.1).1
    have hQ : ContDiffAt ℝ ∞ Q ((b,t),x) := contDiffAt_fst.fst.prodMk contDiffAt_snd
    have hj : ContDiffAt ℝ ∞ (fun p => (p.1,R (Q p))) ((b,t),x) :=
      contDiffAt_fst.prodMk (hR.comp (f := Q) ((b,t),x) hQ)
    have had := ha s hs.1 t ht.1 b _ hs.2.2 hb
    refine ⟨c,G,had.2.1,had.2.2.2.1.comp (f := fun p => (p.1,R (Q p))) ((b,t),x) hj,had.2.2.2.2.comp (f := fun z => reader c (f b z s)) x (h.2 c hs.2.1).2,?_⟩
    have hq : ContinuousAt (fun p => (p.1.1,R (Q p))) ((b,t),x) :=
      continuousAt_fst.fst.prodMk (hR.comp (f := Q) ((b,t),x) hQ).continuousAt
    have hot : ContinuousAt (fun p : (E × ℝ) × Coord n => f p.1.1 p.2 s) ((b,t),x) :=
      h.1.comp (g := fun q : E × Coord n => f q.1 q.2 s) (f := Q) hQ.continuousAt
    filter_upwards [hq (bo.mem_nhds hs.2.2), continuousAt_fst.fst (hv.openU.mem_nhds hb),
      continuousAt_fst.snd (ko.mem_nhds ht.1.1),
      hot (c.openImage.mem_nhds hs.2.1)] with p hB hp hi hm hj
    let z := fun u => A s p.1.1 u (R (Q p))
    have hz : Sol V p.1.1 K (c.param ∘ z) := by
      apply chart_sol hv hp
      intro u hu
      have hw := ha s hs.1 u hu _ _ hB hp
      exact ⟨hw.2.1,hw.2.2.1⟩
    have eq : (c.param ∘ z) s = f p.1.1 p.2 s :=
      (congrArg c.param (ha s hs.1 s hs.1 _ _ hB hp).1).trans (readSpec c hm).2.1
    exact trajectory_unique hv hp ck ((hf _ hp _).restrict (subset_univ _)) hz
      hs.1 eq.symm ⟨hi,hj⟩
  exact near.mono fun t ht => ⟨step r t h₀ ht,step t r ht h₀⟩

omit [CompactSpace Y] in
private lemma regular_solution (hv : SmoothHolomorphicField U D V) (ev : Evolution U V)
    (hb : b ∈ U) {s : ℝ} (hs : s ∈ J) {f : E → Coord n → ℝ → Y}
    (hf : ∀ q ∈ U, ∀ z, Sol V q univ (f q z))
    (c : Patch n Y) (h₀ : ∀ q ∈ U, ∀ z, f q z s = c.param z)
    {x : Coord n} (hx : x ∈ c.dom) {t : ℝ} (ht : t ∈ J) :
    Represented f b x t := by
  have ini : Fixed f b x s := by
    have eq : (fun q : E × Coord n => f q.1 q.2 s) =ᶠ[𝓝 (b,x)] c.param ∘ Prod.snd := by
      filter_upwards [continuousAt_fst (hv.openU.mem_nhds hb)] with q hq
      exact h₀ _ hq _
    refine ⟨((c.hol _ hx).continuousAt.comp continuousAt_snd).congr_of_eventuallyEq eq,?_⟩
    intro d hd
    rw [h₀ b hb] at hd
    refine ⟨((switch_smooth c d hx hd).comp (f := Prod.snd) (b,x) contDiffAt_snd).congr_of_eventuallyEq
      (eq.mono fun _ h => congrArg (reader d) h),?_⟩
    have hd' : DifferentiableAt ℂ (reader d ∘ c.param) x :=
      mdifferentiableAt_iff_differentiableAt.mp ((readSpec d hd).2.2.comp _ (c.hol _ hx))
    exact hd'.congr_of_eventuallyEq (Eventually.of_forall fun z => congrArg (reader d) (h₀ b hb z))
  have all : ∀ r ∈ J, Fixed f b x r := by
    apply propagateOnInterval (convex_Icc (0:ℝ) 1).isPreconnected (Fixed f b x) _ hs ini
    intro r hr
    filter_upwards [local_repr hv ev hb hf x hr, self_mem_nhdsWithin] with q hq h
    exact ⟨fun h' => (hq.1 h').fixed h,fun h' => (hq.2 h').fixed hr⟩
  exact ((local_repr hv ev hb hf x ht).self_of_nhdsWithin ht).1 (all t ht)

omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) 1 Y] [T2Space Y] [CompactSpace Y] in
private lemma Represented.mdifferentiable {f : E → Coord n → ℝ → Y} {x : Coord n} {t : ℝ}
    (h : Represented f b x t) (ht : t ∈ J) :
    MDifferentiableAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) (fun z => f b z t) x := by
  obtain ⟨c,G,hx,_,hh,he⟩ := h
  apply ((c.hol _ hx).comp (f := fun z => G ((b,t),z)) x
    (mdifferentiableAt_iff_differentiableAt.mpr hh)).congr_of_eventuallyEq
  have h₁ : ContinuousAt (fun z : Coord n => ((b,t),z)) x := continuousAt_const.prodMk continuousAt_id
  filter_upwards [h₁.tendsto.eventually he] with y hy
  exact hy ht

omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) 1 Y] [T2Space Y] [CompactSpace Y] in
private lemma Represented.smooth {f : E → Coord n → ℝ → Y} {x : Coord n} {t : ℝ}
    (h : Represented f b x t) (ht : t ∈ J) (d : Patch n Y) (hd : f b x t ∈ chartSet d)
    {W : Set ((E × ℝ) × Coord n)} (hw : ∀ p ∈ W, p.1.2 ∈ J) :
    ContDiffWithinAt ℝ ∞ (fun p : (E × ℝ) × Coord n => reader d (f p.1.1 p.2 p.1.2))
      W ((b,t),x) := by
  obtain ⟨c,G,hx,hs,_,he⟩ := h
  have hd' : c.param (G ((b,t),x)) ∈ chartSet d := (he.self_of_nhds ht) ▸ hd
  apply ((switch_smooth c d hx hd').comp ((b,t),x) hs).contDiffWithinAt.congr_of_eventuallyEq
  · filter_upwards [mem_nhdsWithin_of_mem_nhds he,self_mem_nhdsWithin] with p hp hv
    exact congrArg (reader d) (hp (hw p hv))
  · exact congrArg (reader d) (he.self_of_nhds ht)

/- Joint regularity in a source chart gives joint continuity on the
original manifold. -/
omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) 1 Y] [T2Space Y] [CompactSpace Y] in
private lemma represented_continuity (P : E → Y → ℝ → Y) (c : Patch n Y)
    {t : ℝ} (ht : t ∈ J) {y : Y} (hy : y ∈ chartSet c)
    (h : Represented (fun q z => P q (c.param z)) b (reader c y) t) :
    ContinuousWithinAt (fun p : (E × ℝ) × Y => P p.1.1 p.2 p.1.2)
      ((U ×ˢ J) ×ˢ univ) ((b,t),y) := by
  obtain ⟨d,G,hx,hs,_,he⟩ := h
  let R := fun p : (E × ℝ) × Y => (p.1,reader c p.2)
  have hR : ContinuousAt R ((b,t),y) :=
    continuousAt_fst.prodMk ((readSpec c hy).2.2.continuousAt.comp continuousAt_snd)
  have hc : ContinuousAt (d.param ∘ G ∘ R) ((b,t),y) :=
    (d.hol _ hx).continuousAt.comp (f := G ∘ R) (hs.continuousAt.comp (f := R) hR)
  apply hc.continuousWithinAt.congr_of_eventuallyEq
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hR.tendsto.eventually he),
      mem_nhdsWithin_of_mem_nhds (continuousAt_snd (c.openImage.mem_nhds hy)),
      self_mem_nhdsWithin] with p hp hm hW
    change P p.1.1 p.2 p.1.2 = d.param (G (R p))
    have he' : P p.1.1 (c.param (reader c p.2)) p.1.2 = d.param (G (R p)) := hp hW.1.2
    rwa [(readSpec c hm).2.1] at he'
  · have e : P b (c.param (reader c y)) t = d.param (G ((b,t),reader c y)) := he.self_of_nhds ht
    rw [(readSpec c hy).2.1] at e
    exact e

/-- The time-dependent flow of a smooth family of real holomorphic
vector fields on a compact complex manifold. -/
theorem smoothTimeFlow [FiniteDimensional ℝ E] (hv : SmoothHolomorphicField U D V) :
    ∃ a, SmoothIsotopy U V a := by
  classical
  have ev : Evolution U V := by
    intro c b hb r hr x hx
    exact smoothHolomorphicOde hv.openU hv.openD hv.sub c.openDom (fun q t => V q t c)
      (hv.smooth c) (fun q hq t ht => hv.hol q hq t ht c) hb hr hx
  have ex (s : ℝ) (b : E) (y : Y) :
      ∃ f : ℝ → Y, s ∈ J → b ∈ U → Sol V b univ f ∧ f s = y := by
    by_cases h : s ∈ J ∧ b ∈ U
    · obtain ⟨f,hf⟩ := complete_curve hv ev h.2 h.1 y
      exact ⟨f,fun _ _ => hf⟩
    · exact ⟨fun _ => y,fun hs hb => False.elim (h ⟨hs,hb⟩)⟩
  choose P hp using ex
  have reg {s : ℝ} (hs : s ∈ J) {b : E} (hb : b ∈ U) {t : ℝ} (ht : t ∈ J)
      (c : Patch n Y) {x : Coord n} (hx : x ∈ c.dom) :
      Represented (fun q z => P s q (c.param z)) b x t :=
    regular_solution hv ev hb hs (fun q hq z => (hp s q (c.param z) hs hq).1) c
      (fun q hq z => (hp s q (c.param z) hs hq).2) hx ht
  have hol {s : ℝ} (hs : s ∈ J) {b : E} (hb : b ∈ U) {t : ℝ} (ht : t ∈ J) :
      MDifferentiable 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) (fun y => P s b y t) := by
    intro y
    obtain ⟨c,hy⟩ := has_chart (n := n) y
    have md := (reg hs hb ht c (readSpec c hy).1).mdifferentiable ht
    apply (md.comp y (readSpec c hy).2.2).congr_of_eventuallyEq
    filter_upwards [c.openImage.mem_nhds hy] with z hz
    exact congrArg (fun w => P s b w t) (readSpec c hz).2.1.symm
  have rev {s : ℝ} (hs : s ∈ J) {b : E} (hb : b ∈ U) {t : ℝ} (ht : t ∈ J)
      (y : Y) : P t b (P s b y t) s = y := by
    have hf := hp s b y hs hb
    have hg := hp t b (P s b y t) ht hb
    have eq := trajectory_unique hv hb convex_univ hg.1 hf.1 (s := t)
      ⟨mem_univ _,ht⟩ hg.2
    exact (eq ⟨mem_univ _,hs⟩).trans hf.2
  have h0 : (0 : ℝ) ∈ J := ⟨le_rfl,zero_le_one⟩
  have auto (b : E) (t : ℝ) :
      ∃ a : Bihol n Y, b ∈ U → t ∈ J → ∀ y, a.e y = P 0 b y t := by
    by_cases h : b ∈ U ∧ t ∈ J
    · have h₁ := hol h0 h.1 h.2
      have h₂ := hol h.2 h.1 h0
      let e : Y ≃ₜ Y := {
        toFun := fun y => P 0 b y t
        invFun := fun y => P t b y 0
        left_inv := rev h0 h.1 h.2
        right_inv := rev h.2 h.1 h0
        continuous_toFun := h₁.continuous
        continuous_invFun := h₂.continuous }
      exact ⟨⟨e,h₁,h₂⟩,fun _ _ _ => rfl⟩
    · exact ⟨⟨Homeomorph.refl Y,mdifferentiable_id,mdifferentiable_id⟩,
        fun hb ht => False.elim (h ⟨hb,ht⟩)⟩
  choose a ha using auto
  refine ⟨a,?_,?_,?_,?_⟩
  · intro q hq y
    exact (ha q 0 hq h0 y).trans (hp 0 q y h0 hq).2
  · rintro ⟨⟨q,t⟩,y⟩ ⟨⟨hq,ht⟩,_⟩
    obtain ⟨c,hy⟩ := has_chart (n := n) y
    have hc := represented_continuity (U := U) (P 0) c ht hy
      (reg h0 hq ht c (readSpec c hy).1)
    apply hc.congr_of_eventuallyEq _ (ha q t hq ht y)
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact ha _ _ hp.1.1 hp.1.2 _
  · intro c d
    rintro ⟨⟨q,t⟩,x⟩ ⟨hq,ht,hx,hd⟩
    have hd' : P 0 q (c.param x) t ∈ chartSet d := by
      rw [← ha q t hq ht]; exact hd
    have hr := reg h0 hq ht c hx
    apply ContDiffWithinAt.congr_of_eventuallyEq
      (hr.smooth ht d hd' (W := {p : (E × ℝ) × Coord n | p.1.1 ∈ U ∧ p.1.2 ∈ J ∧
        p.2 ∈ c.dom ∧ (a p.1.1 p.1.2).e (c.param p.2) ∈ chartSet d}) (fun _ h => h.2.1)) _ (congrArg (reader d) (ha q t hq ht _))
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact congrArg (reader d) (ha _ _ hp.1 hp.2.1 _)
  · intro q hq t ht d y hd
    rw [ha q t hq ht] at hd ⊢
    apply ((hp 0 q y h0 hq).1 t ⟨mem_univ _,ht⟩).2 d hd |>.congr_of_eventuallyEq
      _ (congrArg (reader d) (ha q t hq ht y))
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact congrArg (reader d) (ha q r hq hr y)

omit [CompactSpace Y] in
/-- Orbit uniqueness for comparing the evolutions in two parameter charts. -/
theorem SmoothIsotopy.unique {a : E → ℝ → Bihol n Y}
    (hv : SmoothHolomorphicField U D V) (ha : SmoothIsotopy U V a)
    {b : E} (hb : b ∈ U) (z : ℝ → Y) (hz : ContinuousOn z J)
    (hvel : ∀ t ∈ J, ∀ d : Patch n Y, z t ∈ chartSet d →
      HasDerivWithinAt (fun s => reader d (z s)) (V b t d (reader d (z t))) J t)
    (t : ℝ) (ht : t ∈ J) : (a b t).e (z 0) = z t := by
  have hf : Sol V b univ (fun s => (a b s).e (z 0)) := fun s hs =>
    ⟨ha.curve hb _ s hs.2,fun d hd => ha.velocity b hb s hs.2 d _ hd⟩
  have hg : Sol V b univ z := fun s hs => ⟨hz s hs.2,hvel s hs.2⟩
  exact trajectory_unique hv hb convex_univ hf hg (s := 0)
    ⟨mem_univ _,le_rfl,zero_le_one⟩ (ha.zero b hb _) ⟨mem_univ _,ht⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
