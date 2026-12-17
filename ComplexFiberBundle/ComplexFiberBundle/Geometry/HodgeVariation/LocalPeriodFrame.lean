import ComplexFiberBundle.Geometry.PeriodMaps.CurveHodgeMarking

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
open LocalSheaf Flat Picard
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)

structure LocalPeriodFrame (k : ℕ) (W : Opens S) where
  z : ∀ t, t ∈ W → lattice (productsOfCurve family) t ≃ₗ[ℤ] ZVec k
  v : ∀ t, t ∈ W → holomorphic E (productsOfCurve family) t
    ≃ₗ[AnalyticStalk E t] (Fin (k+k) → AnalyticStalk E t)
  b : ∀ t, t ∈ W → fiberQuotient hf family t
    ≃ₗ[AnalyticStalk E t] (Fin k → AnalyticStalk E t)
  z_reg : ∀ t (ht : t ∈ W) x, ZReg (productsOfCurve family) t x ↔
    ∀ᶠ y in 𝓝 t, ∀ hy : y ∈ W, z y hy (x y) = z t ht (x t)
  v_reg : IsFrame (HReg E (productsOfCurve family)) W (fun t h => v t h)
  b_reg : IsFrame (quotientReg hf family) W (fun t h => b t h)
  integral_eq : ∀ t ht m, ∀ᶠ y in 𝓝 t,
    entries (v t ht (coefficient E (productsOfCurve family) t m)) y =
      integerIn k (z t ht m)
  M : S → Matrix (Fin k) (Fin (k+k)) ℂ
  hol_M : ∀ t ∈ W, ∀ i j, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ (fun y => M y i j) t
  p_eq : ∀ t ht x, ∀ᶠ y in 𝓝 t,
    entries (b t ht (Submodule.Quotient.mk x)) y = (M y).mulVec (entries (v t ht x) y)
  real_M : ∀ t ∈ W, Function.Bijective (fun x : RVec k => (M t).mulVec (realIn k x))

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
