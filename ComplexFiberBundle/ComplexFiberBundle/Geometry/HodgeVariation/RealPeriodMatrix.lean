import ComplexFiberBundle.Geometry.HodgeVariation.IntegralPeriodMatrix
import ComplexFiberBundle.Geometry.HodgeVariation.QuotientColumns
import ComplexFiberBundle.Geometry.HodgeVariation.CurveLocalContractions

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


open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod

theorem realLattice_bijective {k : ℕ} (M : Matrix (Fin k) (Fin (k+k)) ℂ)
    (inj : ∀ x : RVec k, M.mulVec (realIn k x) = 0 → x = 0) :
    Function.Bijective (fun x : RVec k => M.mulVec (realIn k x)) := by
  let f := (M.mulVecLin.restrictScalars ℝ).comp (realIn k)
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    exact inj
  have he : Module.finrank ℝ (RVec k) = Module.finrank ℝ (Fin k → ℂ) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (Fin k → ℂ),Complex.finrank_real_complex]
    simp [RVec,two_mul]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩

theorem realProduct_sum {k : ℕ} (M : Matrix (Fin k) (Fin (k+k)) ℂ) (x : RVec k) :
    M.mulVec (realIn k x) = ∑ j, (x j : ℂ) • fun i => M i j := by
  funext i
  rw [Finset.sum_apply,Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm (M i j) (x j : ℂ)

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)

variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

open MovingData
variable {W V : Opens S} {k : ℕ} (h : W ≤ V)
  (q : Fin k → Code (oxCoeff D X) (preOpen hf.continuous V))
  (hq : ∀ t (ht : t ∈ V), Function.Bijective (germFrame hf ht q))

variable {A : CoverDolbeault.OpenCover X X}
  (a : AdaptedFrames.Atlas (E := D) (B := E) f A (Coord 1))
  (ha : a.InverseHolomorphic)
  (z : ∀ t, t ∈ W → lattice (productsOfCurve family) t ≃ₗ[ℤ] ZVec k)

theorem columnSpecialization (t : S) (ht : t ∈ W) (j : Fin (k+k)) :
    letI : ChartedSpace (Coord 1) (CurveFiber f t) := a.fiberChartedSpace t
    frame a ha q t (fun i => integralMatrix hf family z
      (quotientTrivialization hf family surj dim h q hq) t i j) =
    projection 1 (CurveFiber f t) (specialization E (productsOfCurve family) t
      (coefficient E (productsOfCurve family) t ((z t ht).symm (Pi.basisFun ℤ _ j)))) := by
  let _ : ChartedSpace (Coord 1) (CurveFiber f t) := a.fiberChartedSpace t
  rw [integralMatrix_col hf family z _ t ht j,← specialization_commutes _ hf (incl a ha t)]
  let u := coefficient E (productsOfCurve family) t ((z t ht).symm (Pi.basisFun ℤ _ j))
  have e := germFrame_value a ha hf (h ht) q
    (quotientTrivialization hf family surj dim h q hq t ht (Submodule.Quotient.mk u))
  rw [quotientTrivialization_eq] at e
  exact e.symm

include ha in
theorem integralMatrix_real (t : S) (ht : t ∈ W) [ConnectedSpace (CurveFiber f t)] :
    Function.Bijective (fun x : RVec k => (integralMatrix hf family z
      (quotientTrivialization hf family surj dim h q hq) t).mulVec (realIn k x)) := by
  let _ : ChartedSpace (Coord 1) (CurveFiber f t) := a.fiberChartedSpace t
  let _ : IsManifold 𝓘(ℂ,Coord 1) ∞ (CurveFiber f t) :=
    a.fiber_isManifold_of_inverseHolomorphic t ha
  let _ : CompactSpace (CurveFiber f t) := (CompactFamilyCharts.compact_regular family t).1
  apply realLattice_bijective
  intro x hx
  apply projected_linear_independent E (productsOfCurve family) t
    (fiber_local_contractions family t) (z t ht) x
  rw [realProduct_sum] at hx
  have e := congrArg (frame a ha q t) hx
  rw [map_sum,map_zero] at e
  simp only [map_smul,columnSpecialization hf family surj dim h q hq a ha z t ht] at e
  exact e


end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
