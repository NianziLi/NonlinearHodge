import ComplexFiberBundle.Geometry.Mabuchi.PoissonTestTransport

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK.LocalLich
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
    {om : Forms n Y}


omit [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [BorelSpace Y] in
theorem patch_image_open (c : Patch n Y) {U : Set (Coord n)}
    (hU : IsOpen U) (hs : U ⊆ c.dom) : IsOpen (c.param '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact param_nhds c (hs hx) (hU.mem_nhds hx)

omit [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
/-- A measurable scalar equality off a Lebesgue-null set in the patch holds
almost everywhere for Kähler volume on its image. -/
theorem ae_patch (ho : Kahler om) (c : Patch n Y) {U : Set (Coord n)}
    (hU : IsOpen U) (hs : U ⊆ c.dom) {u : Y → ℝ} (hu : Measurable u)
    {v : Scalar n Y} (he : u ∘ c.param =ᵐ[(chartLebesgue n).restrict U] v.val ∘ c.param) :
    u =ᵐ[(kahlerVolume om).restrict (c.param '' U)] v.val := by
  let N := {y | ¬ u y = v.val y}
  have hm : MeasurableSet N := (measurableSet_eq_fun hu v.property.1.measurable).compl
  have hn : (chartLebesgue n) ({z | ¬u (c.param z) = v.val (c.param z)} ∩ U) = 0 := by
    rw [← Measure.restrict_apply' hU.measurableSet]
    exact ae_iff.mp he
  have hsub : c.dom ∩ c.param ⁻¹' (N ∩ c.param '' U) ⊆
      {z | ¬ u (c.param z) = v.val (c.param z)} ∩ U := by
    obtain ⟨r,hr⟩ := c.inverse
    rintro z ⟨hz,hz',w,hw,heq⟩
    have hwz : w = z :=
      (hr w (hs hw)).1.symm.trans ((congrArg r heq).trans (hr z hz).1)
    exact ⟨hz',hwz ▸ hw⟩
  apply ae_iff.mpr
  change (kahlerVolume om).restrict (c.param '' U) N = 0
  rw [Measure.restrict_apply hm, volume_in_chart ho c
    (hm.inter (patch_image_open c hU hs).measurableSet) (inter_subset_right.trans (image_mono hs)),
    Measure.restrict_eq_zero.mpr (measure_mono_null hsub hn), lintegral_zero_measure]

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK.LocalLich
