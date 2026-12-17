import ComplexFiberBundle.Geometry.HodgeVariation.RealLatticeProjection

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
/-- A real-valued character of a finitely generated group takes values
in a finitely generated subgroup of ℝ. Use integral coordinates in that
subgroup before rewriting each integer character in the chosen basis. -/
theorem character_spans {A : Type} [AddCommGroup A] [Module.Finite ℤ A] {n : ℕ}
    (b : (Fin n → ℤ) ≃ₗ[ℤ] (A →+ ℤ)) (c : A →+ ℝ) :
    ∃ x : Fin n → ℝ, ∀ z : A, ∑ i, x i * (b (Pi.basisFun ℤ (Fin n) i) z : ℝ) = c z := by
  let R := LinearMap.range c.toIntLinearMap
  let _ : Module.Finite ℤ R := Module.Finite.range _
  let B := Module.Free.chooseBasis ℤ R
  let _ := Module.Free.ChooseBasisIndex.fintype ℤ R
  let u : A →ₗ[ℤ] R := c.toIntLinearMap.rangeRestrict
  let m := fun j => ((B.coord j).comp u).toAddMonoidHom
  have hm (j) (z : A) :
      ∑ i, (b.symm (m j) i : ℝ) * (b (Pi.basisFun ℤ (Fin n) i) z : ℝ) = B.repr (u z) j := by
    have he := congrArg b ((Pi.basisFun ℤ (Fin n)).sum_repr (b.symm (m j)))
    rw [b.apply_symm_apply,map_sum] at he
    simp only [map_smul] at he
    have ht := DFunLike.congr_fun he z
    have hz : ∑ i, b.symm (m j) i * b (Pi.basisFun ℤ (Fin n) i) z = B.repr (u z) j := by
      simpa [AddMonoidHom.finsetSum_apply,m,Module.Basis.coord_apply] using ht
    exact_mod_cast hz
  refine ⟨fun i => ∑ j, (B j).val * (b.symm (m j) i : ℝ),?_⟩
  intro z
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,hm]
  have he := congrArg R.subtype (B.sum_repr (u z))
  simp only [map_sum,map_smul,zsmul_eq_mul] at he
  simp only [mul_comm (B _).val]
  exact he

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod
end
