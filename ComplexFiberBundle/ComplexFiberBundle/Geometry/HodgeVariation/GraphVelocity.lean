import ComplexFiberBundle.Geometry.HodgeVariation.GraphPolarization
import ComplexFiberBundle.Geometry.HodgeVariation.GraphFlatDolbeault

/-! Both twisted identities applied to the unique residual action, with
no differentiability assumption on a putative extension at zero. -/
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

open ComplexFiberBundle.Geometry.PeriodMaps
open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
namespace LocalGraph
variable (m : LocalGraph hf family k) (r : S) (hr : r ∈ m.dom)
    {W : Opens S} (s : W) (hs : s.val ∈ m.dom)


variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]
    (Q : RealForm k) (hQ : ∀ x y, Q x y = -Q y x)
    (hn : polarizedNear (m.chartPeriod r) (center E r) Q)

include hQ hn hr in
theorem twisted (v : Two k) :
    TwistedPoint (m.chartPeriod r) (center E r) Q (m.imPart r)
      (complexCotangentEquiv.symm v) := by
  have h := m.chart_hol r hr
  apply twisted_point _ _ _ _ h _ hQ hn
  rw [m.chart_eq,m.im_val r hr]

/-- This formula simultaneously reconstructs from the residue and
recovers it from the orthogonal-lift difference. -/
def FromResidual (v : Two k) : Prop :=
  let π := m.chartPeriod r
  let b := center E r
  let z := complexCotangentEquiv.symm v
  let w := logToDol (m.π r) v
  let Y := m.imPart r
  ∀ (ξ : E) (F : ℂ → Two k), ContinuousAt F 0 →
    (∀ t : ℂ, t ≠ 0 → horizontal π b ξ w t (F t)) →
      let θ := complexCotangentEquiv.symm (F 0)
      let Δ := difference π b ξ Y z
      cotangentAntiholomorphicGM π b ξ z = complexCotangentEquiv (Polarized.B (A Y θ)) ∧
      (∀ a, Orthogonal π b Q z ξ a ↔ a = -(logCoord (m.rePart r) Y Δ)) ∧
      Δ = (2 * Real.sqrt 2) • (beta Y).symm θ ∧
      (2 * Real.sqrt 2)⁻¹ • beta Y Δ = θ

include hQ hn hr in
theorem from_residual (v : Two k) : m.FromResidual r Q v := by
  unfold FromResidual
  intro π b z w Y ξ F hF hf' θ Δ
  have he : (periodMatrixParts (π b)).1 = m.rePart r := by
    unfold π b rePart
    rw [m.chart_eq]
  have hw : w = complexCotangentEquiv
      (horizontalCoordinates (periodMatrixParts (π b)).1 (periodMatrixParts (π b)).2 z) := by
    unfold π b
    rw [m.chart_eq];rfl
  have e := CurveRank.unique_lift π b ξ (m.chart_hol r hr) w F hF hf'
  have et := (m.twisted r hr Q hQ hn v).2.2.2.2 ξ
  have hθ : θ = complexCotangentEquiv.symm (residue π b ξ (complexCotangentEquiv
      (horizontalCoordinates (periodMatrixParts (π b)).1 (periodMatrixParts (π b)).2 z))) := by
    unfold θ
    rw [e,hw]
  rw [hθ,← he]
  exact ⟨et.2.2.1,et.2.1,et.2.2.2⟩
end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
