import ComplexFiberBundle.Geometry.HodgeVariation.IntegralCharacters
import ComplexFiberBundle.Geometry.HodgeVariation.RealProjectionInjective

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

theorem specialization_conjugation (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E S] (p : Products f) (s : S) (m : lattice p s) :
    conjugation _ (Flat.specialization E p s (coefficient E p s m)) =
      Flat.specialization E p s (coefficient E p s m) := by
  refine Quot.inductionOn m ?_
  rintro ⟨U,hs,a⟩
  refine Quot.inductionOn a ?_
  intro u
  let q := castRep (restrictZ p hs u)
  change cls _ ((conjugate _).mapCode q) = cls _ q
  apply cls_ext
  intro x y
  exact map_intCast (starRingEnd ℂ) ((restrictZ p hs u).rep x y)

/-- A real linear relation among projected integral periods is zero.
The chosen integral frame belongs to the actual local system stalk. -/
theorem projected_linear_independent (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E S] (p : Products f) (s : S)
    [ChartedSpace (Coord 1) (CurveFiber f s)]
    [IsManifold 𝓘(ℂ, Coord 1) ∞ (CurveFiber f s)]
    [CompactSpace (CurveFiber f s)] [ConnectedSpace (CurveFiber f s)]
    (hl : HasLocalContractions (CurveFiber f s)) {n : ℕ}
    (z : lattice p s ≃ₗ[ℤ] (Fin n → ℤ)) (x : Fin n → ℝ)
    (hp : ∑ i, (x i : ℂ) • projection 1 (CurveFiber f s)
      (Flat.specialization E p s (coefficient E p s (z.symm (Pi.basisFun ℤ (Fin n) i)))) = 0) :
    x = 0 := by
  let m := fun i => z.symm (Pi.basisFun ℤ (Fin n) i)
  let w := fun i => Flat.specialization E p s (coefficient E p s (m i))
  let u := ∑ i, (x i : ℂ) • w i
  have huv : conjugation _ u = u := by
    unfold u
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smulₛₗ,Complex.conj_ofReal,show conjugation _ (w i) = w i from
      specialization_conjugation E p s (m i)]
  have hu : projection 1 _ u = 0 := by
    unfold u
    rw [map_sum]
    simp only [map_smul]
    exact hp
  have hu' := real_projection_injective u huv hu
  have he := congrArg (complexEval _) hu'
  simp only [u,w,map_sum,map_smul,map_zero,specialize_integral] at he
  apply character_independent (z.symm.trans (latticeEquiv p s hl))
  intro c
  have he' := DFunLike.congr_fun he c
  simp only [AddMonoidHom.finsetSum_apply,AddMonoidHom.smul_apply,AddMonoidHom.zero_apply,
    smul_eq_mul] at he'
  rw [← he']
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod
end
