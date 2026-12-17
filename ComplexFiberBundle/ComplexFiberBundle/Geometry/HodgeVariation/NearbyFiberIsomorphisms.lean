import ComplexFiberBundle.Geometry.HodgeVariation.CompareProductFamilies

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open DiskMotion DiskMotion.LocalDirections TrimmedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates SurfaceMarking
open SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedGluing

variable {X Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Z] {A : Type*} {V : A → Set Z} {ι : Type}
  {D : CurveDisks X ι}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]


namespace ProductComparison

def InCharts (c : OpenPartialHomeomorph (W × Z) (W × ℂ))
    (d : OpenPartialHomeomorph (B × X) (B × ℂ)) (w : W) (b : B) (f : Z ≃ₜ X)
    (z : Z) : Prop :=
  (w,z) ∈ c.source ∧ (b,f z) ∈ d.source ∧
  ∃ a : ℂ → ℂ, AnalyticAt ℂ a (c (w,z)).2 ∧
    ∀ᶠ y in 𝓝 z, (d (b,f y)).2 = a (c (w,y)).2

variable {c : OpenPartialHomeomorph (W × Z) (W × ℂ)}
    {d : OpenPartialHomeomorph (B × X) (B × ℂ)}
    {t : W → B} {e : W → Z ≃ₜ X} {z : Z}

omit [ChartedSpace ℂ X] [NormedSpace ℂ B] in
theorem Corresponds.forward (h : Corresponds c d t e z)
    (hc : ∀ q ∈ c.source, (c q).1 = q.1)
    (ht : ContinuousAt t 0)
    (he : ContinuousAt (fun q : W × Z => e q.1 q.2) (0,z)) :
    ∀ᶠ q : W × Z in 𝓝 (0,z), InCharts c d q.1 (t q.1) (e q.1) q.2 := by
  obtain ⟨h₁,h₂,⟨a,ha,ha'⟩,_⟩ := h
  have hm : ContinuousAt (fun q : W × Z => (t q.1,e q.1 q.2)) (0,z) :=
    (ht.comp (f := Prod.fst) (x := (0,z)) continuousAt_fst).prodMk he
  filter_upwards [c.open_source.mem_nhds h₁,hm.eventually (d.open_source.mem_nhds h₂),
    (c.continuousAt h₁).eventually ha.eventually_analyticAt,eventually_eventually_nhds.mpr ha']
    with q hq hq' hx hy
  refine ⟨hq,hq',fun w => a (q.1,w),?_,?_⟩
  · have hh : AnalyticAt ℂ (fun w : ℂ => (q.1,w)) (c q).2 := analyticAt_const.prod analyticAt_id
    exact hx.comp_of_eq hh (Prod.ext (hc q hq).symm rfl)
  · have hh : ContinuousAt (fun y : Z => (q.1,y)) q.2 := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hh.eventually hy,hh.eventually (c.open_source.mem_nhds hq)] with y he' hm'
    exact he'.trans (congrArg a (Prod.ext (hc _ hm') rfl))

omit [ChartedSpace ℂ X] [NormedSpace ℂ B] in
theorem Corresponds.backward (h : Corresponds c d t e z)
    (ht : ContinuousAt t 0)
    (hi : ContinuousAt (fun q : W × X => (e q.1).symm q.2) (0,e 0 z)) :
    ∀ᶠ q : W × X in 𝓝 (0,e 0 z), InCharts d c (t q.1) q.1 (e q.1).symm q.2 := by
  obtain ⟨h₁,h₂,_,b,hb,hb'⟩ := h
  have hm : ContinuousAt (fun q : W × X => (t q.1,q.2)) (0,e 0 z) :=
    (ht.comp (f := Prod.fst) (x := (0,e 0 z)) continuousAt_fst).prodMk continuousAt_snd
  have hv : ContinuousAt (fun q : W × X => (q.1,(d (t q.1,q.2)).2)) (0,e 0 z) :=
    continuousAt_fst.prodMk (((d.continuousAt h₂).comp (f := fun q : W × X => (t q.1,q.2)) hm).snd)
  have hc' : (0,(e 0).symm (e 0 z)) ∈ c.source := by rwa [Homeomorph.symm_apply_apply]
  filter_upwards [hm.eventually (d.open_source.mem_nhds h₂),
    (continuousAt_fst.prodMk hi).eventually (c.open_source.mem_nhds hc'),
    hv.eventually hb.eventually_analyticAt,eventually_eventually_nhds.mpr hb'] with q hq hq' hx hy
  refine ⟨hq,hq',fun w => b (q.1,w),?_,?_⟩
  · have hh : AnalyticAt ℂ (fun w : ℂ => (q.1,w)) (d (t q.1,q.2)).2 :=
      analyticAt_const.prod analyticAt_id
    exact hx.comp_of_eq hh rfl
  · have hh : ContinuousAt (fun y : X => (q.1,y)) q.2 := continuousAt_const.prodMk continuousAt_id
    exact hh.eventually hy


variable [ChartedSpace ℂ Z] {ι' κ κ' : Type} {D' : CurveDisks Z ι'}
  {M : Cover D B κ} {N : Cover D' W κ'}
  (E : M.Embeddings) (F : N.Embeddings)
  [CompleteSpace B] [CompleteSpace W]

def liftMap (u : F.base) (v : E.base) (f : Z ≃ₜ X) :
    Fiber F.projection u ≃ₜ Fiber E.projection v :=
  ((F.includeFiber u).symm.trans f).trans (E.includeFiber v)

theorem map_hol (u : F.base) (v : E.base) (f : Z ≃ₜ X)
    (h : ∀ z, ∃ i j, InCharts (F.chart i) (E.chart j) u.val v.val f z) :
    HolomorphicMap (liftMap E F u v f) := by
  intro x
  obtain ⟨i,j,hx,hy,a,ha,he⟩ := h x.val.2
  rw [F.source_eq] at hx
  rw [E.source_eq] at hy
  apply (adapted_iff (f := liftMap E F u v f) (F.adapted_fiberChart i u x hx.2)
    (E.adapted_fiberChart j v _ hy.2)).mp
  let p := F.fiberChart i u
  have hp : x ∈ p.source := hx.2
  apply (show AnalyticAt ℂ a (p x) from ha).congr
  have hk : Tendsto (fun z => (p.symm z).val.2) (𝓝 (p x)) (𝓝 x.val.2) := by
    have hv : ContinuousAt (fun y => (p.symm y).val.2) (p x) :=
      continuous_subtype_val.snd.continuousAt.comp (f := p.symm) (p.continuousAt_symm (p.map_source hp))
    have ht := hv.tendsto
    simp only [p.left_inv hp] at ht
    exact ht
  filter_upwards [p.open_target.mem_nhds (p.map_source hp),hk.eventually he] with t ht ht'
  exact (congrArg a (p.right_inv ht)).symm.trans ht'.symm

theorem equivalence_near [CompactSpace X] [CompactSpace Z]
    (ht : ContinuousAt t 0)
    (he : ∀ z, ContinuousAt (fun q : W × Z => e q.1 q.2) (0,z))
    (hi : ∀ x, ContinuousAt (fun q : W × X => (e q.1).symm q.2) (0,x))
    (h : ∀ z, ∃ i j, Corresponds (F.chart i) (E.chart j) t e z) :
    ∀ᶠ w in 𝓝 (0:W), ∀ (u : F.base) (v : E.base), u.val = w → v.val = t w →
      HolomorphicMap (liftMap E F u v (e w)) ∧
      HolomorphicMap (liftMap E F u v (e w)).symm := by
  have h₁ : ∀ z, ∀ᶠ q : W × Z in 𝓝 (0,z),
      ∃ i j, InCharts (F.chart i) (E.chart j) q.1 (t q.1) (e q.1) q.2 := by
    intro z
    obtain ⟨i,j,he'⟩ := h z
    exact (he'.forward (fun q _ => F.chart_fst i q) ht (he z)).mono
      fun _ hh => ⟨i,j,hh⟩
  have h₂ : ∀ x, ∀ᶠ q : W × X in 𝓝 (0,x),
      ∃ j i, InCharts (E.chart j) (F.chart i) (t q.1) q.1 (e q.1).symm q.2 := by
    intro x
    obtain ⟨z,rfl⟩ := (e 0).surjective x
    obtain ⟨i,j,he'⟩ := h z
    exact (he'.backward ht (hi _)).mono fun _ hh => ⟨j,i,hh⟩
  filter_upwards [uniform h₁,uniform h₂] with w hw hw'
  intro u v hu hv
  refine ⟨map_hol E F u v _ ?_,map_hol F E v u (e w).symm ?_⟩
  · rw [hu,hv]; exact hw
  · rw [hu,hv]; exact hw'

end ProductComparison
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
