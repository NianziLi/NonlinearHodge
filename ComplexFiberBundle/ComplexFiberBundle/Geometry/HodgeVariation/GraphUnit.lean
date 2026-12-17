import ComplexFiberBundle.Geometry.HodgeVariation.GraphKernel
import ComplexFiberBundle.Geometry.HodgeVariation.GraphActualTest
import ComplexFiberBundle.Geometry.HodgeVariation.RealPeriodSum
import ComplexFiberBundle.Geometry.HodgeVariation.PolarizedHorizontal

/-! Continuous local choices of the invertible imaginary part. -/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TensorProduct
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
open LocalSheaf Flat Picard RelativeDifferential
open ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
open NonlinearHodge.PaperGeometry.PeriodCoordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    {hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f} {family : SmoothProjectiveCurves f}
    {k : ℕ}

open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
namespace LocalGraph
variable (m : LocalGraph hf family k) (r : S) (hr : r ∈ m.dom)
    {W : Opens S} (s : W) (hs : s.val ∈ m.dom)


def rePart (t : S) := (periodMatrixParts (m.π t)).1

open Classical in
def imPart (t : S) : (FamilyEnd k)ˣ :=
  if h : t ∈ m.dom then (m.unit t h).unit else 1

include hr in
theorem im_val : (m.imPart r).val = (periodMatrixParts (m.π r)).2 := by
  unfold imPart
  rw [dite_eq_left hr]
  rfl

include hr in
theorem re_cont : ContinuousAt m.rePart r :=
  (periodMatrixParts.continuous.continuousAt.comp (m.hol r hr).continuousAt).fst

include hr in
theorem im_cont : ContinuousAt m.imPart r := by
  apply Units.isOpenEmbedding_val.isInducing.continuousAt_iff.mpr
  have h : ContinuousAt (fun t => (periodMatrixParts (m.π t)).2) r :=
    (periodMatrixParts.continuous.continuousAt.comp (m.hol r hr).continuousAt).snd
  exact h.congr (Filter.EventuallyEq.symm
    ((m.dom.isOpen.eventually_mem hr).mono fun y hy => m.im_val y hy))

include hr in
theorem chart_polarized (Q : ((Fin k → ℝ) × (Fin k → ℝ)) →L[ℝ]
     ((Fin k → ℝ) × (Fin k → ℝ)) →L[ℝ] ℝ)
    (h : ∀ᶠ t in 𝓝 r, Polarized.Compatible Q (m.rePart t) (m.imPart t)) :
    polarizedNear (m.chartPeriod r) (center E r) Q := by
  filter_upwards [(chart_tendsto E r).eventually h,
    (chart_tendsto E r).eventually (m.dom.isOpen.eventually_mem hr)] with x hx he
  exact ⟨_,(m.im_val _ he).symm,hx⟩
end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
