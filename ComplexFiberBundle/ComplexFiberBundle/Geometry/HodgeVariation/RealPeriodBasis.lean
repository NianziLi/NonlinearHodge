import ComplexFiberBundle.Geometry.HodgeVariation.CurveLocalContractions
import ComplexFiberBundle.Geometry.HodgeVariation.RealCharacterSpan
import ComplexFiberBundle.Geometry.PeriodMaps.CurveKahlerMetric

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold ContDiff ComplexConjugate
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod
open DirectImage RealPeriod Cohomology

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    (p : Products f) (s : S)
    [ChartedSpace (Coord 1) (CurveFiber f s)]
    [IsManifold 𝓘(ℂ, Coord 1) ∞ (CurveFiber f s)]
    [CompactSpace (CurveFiber f s)] [T2Space (CurveFiber f s)] [ConnectedSpace (CurveFiber f s)]
    {n : ℕ} (z : lattice p s ≃ₗ[ℤ] (Fin n → ℤ))

omit [ChartedSpace (Coord 1) (CurveFiber f s)] [IsManifold 𝓘(ℂ, Coord 1) ∞ (CurveFiber f s)] in
/-- Every real Čech class is an actual real linear combination of
restrictions of integral stalk classes. No homology basis is prescribed. -/
theorem real_class_spanned (hl : HasLocalContractions (CurveFiber f s))
    (a : Code (realCoeff (CurveFiber f s)) ⊤) :
    ∃ x : Fin n → ℝ, ∑ i, (x i : ℂ) • Flat.specialization E p s
      (coefficient E p s (z.symm (Pi.basisFun ℤ (Fin n) i))) =
        cls _ ((realToComplex (CurveFiber f s)).mapCode a) := by
  let _ : Module.Finite ℤ (IntegralH1 (CurveFiber f s)) := integralH1_finite hl
  let b := z.symm.trans (latticeEquiv p s hl)
  obtain ⟨x,hx⟩ := character_spans b (cycles (X := CurveFiber f s) (A := ℝ) a)
  refine ⟨x,?_⟩
  apply (complexEquiv hl).symm.injective
  change complexEval (CurveFiber f s) _ = complexEval (CurveFiber f s) _
  simp only [map_sum,map_smul,specialize_integral]
  apply AddMonoidHom.ext
  intro c
  simp only [AddMonoidHom.finsetSum_apply,AddMonoidHom.smul_apply,smul_eq_mul]
  let q := (realToComplex (CurveFiber f s)).mapCode a
  change _ = cycles (A := ℂ) q c
  rw [cycles_map (A := ℝ) a Complex.ofRealHom.toAddMonoidHom q (fun _ _ => rfl)]
  change ∑ i, (x i : ℂ) * ((b (Pi.basisFun ℤ (Fin n) i) c : ℤ) : ℂ) =
    ((cycles (A := ℝ) a c : ℝ) : ℂ)
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast]
    using congrArg Complex.ofReal (hx c)

/-- In every integral frame, specialization followed by Hodge projection
provides real coordinates on H¹(O) of the compact complex curve. -/
theorem projected_basis_bijective :
    Function.Bijective (fun x : Fin n → ℝ =>
      ∑ i, (x i : ℂ) • projection 1 (CurveFiber f s)
        (Flat.specialization E p s (coefficient E p s (z.symm (Pi.basisFun ℤ (Fin n) i))))) := by
  have hl := coordinate_local_contractions (CurveFiber f s)
  constructor
  · intro x y he
    apply sub_eq_zero.mp
    apply projected_linear_independent E p s hl z
    simp only [Pi.sub_apply,Complex.ofReal_sub,sub_smul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr he
  · let _ : MeasurableSpace (CurveFiber f s) := borel _
    let _ : BorelSpace (CurveFiber f s) := ⟨rfl⟩
    obtain ⟨om,hom⟩ := curve_kahler (CurveFiber f s)
    intro v
    obtain ⟨u,hu⟩ := (realPeriodComparison hom).surjective v
    obtain ⟨a,ha⟩ := Quot.exists_rep u
    rw [← ha] at hu
    obtain ⟨x,hx⟩ := real_class_spanned E p s z hl a
    refine ⟨x,?_⟩
    have h := congrArg (projection 1 (CurveFiber f s)) hx
    simp only [map_sum,map_smul] at h
    exact h.trans hu

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod
end
