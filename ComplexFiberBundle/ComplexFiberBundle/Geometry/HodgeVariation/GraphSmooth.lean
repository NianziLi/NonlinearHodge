import ComplexFiberBundle.Geometry.HodgeVariation.GraphMetricNorm
import ComplexFiberBundle.Geometry.HodgeVariation.PeriodJointSmooth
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

namespace LocalGraph
variable (m : LocalGraph hf family k) (r : S) (hr : r ∈ m.dom)
    {W : Opens S} (s : W) (hs : s.val ∈ m.dom)


open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized

local notation "C" => Coordinates (Fin k → ℝ)
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]
    (Q : RealForm k)

def SmoothMetricTwist : Prop :=
  let π := m.chartPeriod r
  let Y := m.imPart ∘ (chartAt E r).symm
  let x := center E r
  ∀ v w : C,
    ContDiffAt ℝ ∞ (fun a : E × C => A (Y a.1) a.2) (x,v) ∧
    ContDiffAt ℝ ∞ (fun a : E × C => beta (Y a.1) a.2) (x,v) ∧
    ContDiffAt ℝ ∞ (fun a : E × C => (beta (Y a.1)).symm a.2) (x,v) ∧
    ContDiffAt ℝ ∞ (fun a : E × C × C =>
      metric (periodMatrixParts (π a.1)).1 (Y a.1) Q a.2.1 a.2.2) (x,v,w) ∧
    ContDiffAt ℝ ∞ (fun a : E × C => potential π Q a.1 a.2) (x,v) ∧
    ContDiffAt ℝ ∞ (fun a : E × C => logCoord (realMatrix π a.1) (Y a.1) a.2) (x,v) ∧
    ContDiffAt ℝ ∞ (fun a : E × C => (logCoord (realMatrix π a.1) (Y a.1)).symm a.2) (x,v) ∧
    ContDiffAt ℝ ∞ (fun a : E × C =>
      horizontalCoordinates (periodMatrixParts (π a.1)).1 (periodMatrixParts (π a.1)).2 a.2)
        (x,v)

include hr in
theorem smooth_metric_twist : m.SmoothMetricTwist r Q := by
  have hπ : ∀ᶠ y in 𝓝 (center E r), DifferentiableAt ℂ (m.chartPeriod r) y :=
    in_chart (m.dom.isOpen.eventually_mem hr |>.mono fun y hy => m.hol y hy)
  have hy : ∀ᶠ y in 𝓝 (center E r),
      ((m.imPart ∘ (chartAt E r).symm) y).val = (periodMatrixParts (m.chartPeriod r y)).2 := by
    filter_upwards [(chart_tendsto E r).eventually (m.dom.isOpen.eventually_mem hr)] with y h
    exact m.im_val _ h
  exact smooth_period_twist Q hπ hy

def NormLaw : Prop :=
  let X := m.rePart r
  let Y := m.imPart r
  (∀ v w : C, metric X Y Q ((A Y - Polarized.B : C →ₗ[ℝ] C) v) ((A Y - Polarized.B : C →ₗ[ℝ] C) w) =
    2 * metric X Y Q v w) ∧
  hodgeOpNorm X Y Q (A Y - Polarized.B : C →ₗ[ℝ] C) = Real.sqrt 2

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem norm_law (hk : 0 < k) (hQ : ∀ x y, Q x y = -Q y x)
    (hc : Polarized.Compatible Q (m.rePart r) (m.imPart r)) :
    m.NormLaw r Q :=
  ⟨metric_sub _ _ _ hQ hc,norm_sub _ _ _ hk hQ hc⟩
end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
