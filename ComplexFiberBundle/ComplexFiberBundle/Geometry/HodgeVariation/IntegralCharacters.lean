import ComplexFiberBundle.Geometry.PeriodMaps.StalkPeriods
import Mathlib.LinearAlgebra.FreeModule.PID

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
/-- Finite real combinations of an integral basis of characters are
detected on cycles. The finitely many scalar coefficients generate a
free abelian group, whose integral coordinates separate its elements. -/
theorem character_independent {A : Type} [AddCommGroup A] {n : ℕ}
    (b : (Fin n → ℤ) ≃ₗ[ℤ] (A →+ ℤ)) (x : Fin n → ℝ)
    (h : ∀ z : A, ∑ i, ((b (Pi.basisFun ℤ (Fin n) i) z : ℤ) : ℂ) * (x i : ℂ) = 0) :
    x = 0 := by
  let R := Submodule.span ℤ (Set.range fun i => (x i : ℂ))
  let _ : Module.Finite ℤ R := Module.Finite.span_of_finite ℤ (Set.finite_range _)
  let B := Module.Free.chooseBasis ℤ R
  let u : Fin n → R := fun i => ⟨x i, Submodule.subset_span ⟨i,rfl⟩⟩
  have hu (z : A) : ∑ i, b (Pi.basisFun ℤ (Fin n) i) z • u i = 0 := by
    apply Subtype.ext
    change R.subtype (∑ i, b (Pi.basisFun ℤ (Fin n) i) z • u i) = 0
    simpa only [map_sum,map_smul,show ∀ i, R.subtype (u i) = (x i : ℂ) from fun _ => rfl,
      zsmul_eq_mul] using h z
  have hc (l : R →ₗ[ℤ] ℤ) : (fun i => l (u i)) = 0 := by
    apply b.injective
    rw [map_zero,← (Pi.basisFun ℤ (Fin n)).sum_repr (fun i => l (u i)),map_sum]
    simp only [map_smul]
    ext z
    have he := congrArg l (hu z)
    simpa [map_sum,map_smul,AddMonoidHom.finsetSum_apply,mul_comm] using he
  funext i
  have hi : u i = 0 := by
    apply B.ext_elem
    intro j
    rw [map_zero]
    exact congrFun (hc (B.coord j)) i
  have hi' : (x i : ℂ) = 0 := congrArg Subtype.val hi
  exact Complex.ofReal_eq_zero.mp hi'

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod
end
