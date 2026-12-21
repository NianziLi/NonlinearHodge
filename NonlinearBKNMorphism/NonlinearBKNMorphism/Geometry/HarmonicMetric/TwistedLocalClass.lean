import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexAnalytic
import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedPotential

/-!
# Testing the Chern class in split charts

The local theta and hyperplane weights recover the metric in any
holomorphic patch. This proves class membership with zero primitive.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace NonlinearBKNMorphism.Polarized.Jumping.FlatFS

set_option maxHeartbeats 850000

variable {Y ι : Type*} [TopologicalSpace Y] [ChartedSpace Z Y] [MeasurableSpace Y]

theorem param_hol {e : OpenPartialHomeomorph Y Z} (d : Patch 2 Y)
    (hd : d.dom = e.target) (hp : d.param = e.symm)
    (c : Patch 2 Y) {x : Z} (hx : x ∈ c.dom) (hy : c.param x ∈ e.source) :
    ContDiffAt ℂ ∞ (e ∘ c.param) x := by
  obtain ⟨r,hr⟩ := d.inverse
  have h (y : Y) (hy : y ∈ e.source) :
      r y = e y ∧ MDifferentiableAt 𝓘(ℂ,Z) 𝓘(ℂ,Z) r y := by
    have a := hr (e y) (hd.symm ▸ e.map_source hy)
    rwa [hp,e.left_inv hy] at a
  have hu : ∀ᶠ z in 𝓝 x, c.param z ∈ e.source :=
    ((c.hol x hx).continuousAt).eventually (e.open_source.eventually_mem hy)
  apply ContDiffAt.congr_of_eventuallyEq (f := r ∘ c.param) _ (hu.mono
    fun y hy => (h _ hy).1.symm)
  have regular : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ (r ∘ c.param) z := by
    filter_upwards [hu,c.openDom.eventually_mem hx] with y hy hy'
    exact mdifferentiableAt_iff_differentiableAt.mp ((h _ hy).2.comp y (c.hol y hy'))
  obtain ⟨U,hU,ho,hx'⟩ := mem_nhds_iff.mp regular
  have hdiff : DifferentiableOn ℂ (r ∘ c.param) U :=
    fun y h => (show DifferentiableAt ℂ _ y from hU h).differentiableWithinAt
  exact (NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_analyticOnNhd
    ho hdiff x hx').contDiffAt

theorem line_class (L : LineAtlas 2 Y ι) (e : ι → OpenPartialHomeomorph Y Z)
    (d : ι → Patch 2 Y) (hd : ∀ i, (d i).dom = (e i).target)
    (hp : ∀ i, (d i).param = (e i).symm)
    (hu : ∀ i, L.U i = (e i).source)
    (hw : ∀ i j y, y ∈ L.U i → y ∈ L.U j →
      linePotential (e j y) = linePotential (e i y) + height (L.τ i j y))
    {om : Forms 2 Y} (ho : Kahler om)
    (hl : ∀ i x, x ∈ (d i).dom → om (d i) x = metric 1 (Real.pi)⁻¹ x) :
    InChernClass L om := by
  let f : ι → Y → ℝ := fun i => linePotential ∘ e i
  have hs (i : ι) (c : Patch 2 Y) (x : Z) (hx : x ∈ c.dom) (hy : c.param x ∈ L.U i) :
      ContDiffAt ℂ ∞ (e i ∘ c.param) x :=
    param_hol (d i) (hd i) (hp i) c hx (hu i ▸ hy)
  refine ⟨f,fun _ _ => 0,⟨fun i c x hx hy =>
    linePotential_smooth.contDiffAt.comp x ((hs i c x hx hy).restrict_scalars ℝ),hw⟩,
    ⟨fun _ _ _ _ => contDiffAt_const,fun _ _ _ _ _ _ _ _ => rfl⟩,?_⟩
  intro i c x hx hy v w
  let g := e i ∘ c.param
  have hg := hs i c x hx hy
  have hx' : c.param x ∈ (e i).source := hu i ▸ hy
  have ht : g x ∈ (d i).dom := (hd i).symm ▸ (e i).map_source hx'
  have hparam : ∀ᶠ y in 𝓝 x, c.param y = (d i).param (g y) := by
    filter_upwards [(c.hol _ hx).continuousAt.eventually ((e i).open_source.eventually_mem hx')]
      with y hy'
    rw [hp]
    exact ((e i).left_inv hy').symm
  have h := ho.2 c (d i) x g hx ht (hg.differentiableAt (by simp)) hparam v w
  have he : ddc (f i) c x v w = curv (linePotential ∘ g) x v w :=
    (curv_apply _ _ _ _).symm
  rw [h,hl i _ ht,he,linePotential_pull hg,sub_self]
  rw [localExterior,fderiv_const_apply,altJet_apply]
  simp

end NonlinearBKNMorphism.Polarized.Jumping.FlatFS

