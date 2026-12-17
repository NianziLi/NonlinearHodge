import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

noncomputable section
open Module
namespace ComplexFiberBundle.Geometry.HarmonicMetrics

variable {L V : Type*} [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
    [AddCommGroup V] [Module ℂ V]
    (p : L →ₗ[ℂ] Module.End ℂ V) (B : LinearMap.BilinForm ℂ L) (hB : B.Nondegenerate)

/-- Contract the endomorphism-valued product using the inverse of B. -/
def casimir : Module.End ℂ V :=
  let b := finBasis ℂ L
  ∑ i, p (B.dualBasis hB b i) * p (b i)

/-- The contraction is independent of the choice of basis. -/
theorem casimir_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Basis ι ℂ L) :
    casimir p B hB = ∑ j, p (B.dualBasis hB c j) * p (c j) := by
  let b := finBasis ℂ L
  have h (i) : p (B.dualBasis hB b i) =
      ∑ j, b.repr (c j) i • p (B.dualBasis hB c j) := by
    have e := congrArg p ((B.dualBasis hB c).sum_repr (B.dualBasis hB b i))
    rw [map_sum] at e
    refine e.symm.trans ?_
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, LinearMap.BilinForm.dualBasis_repr_apply]
    congr 1
    rw [LinearMap.BilinForm.dualBasis, Basis.map_apply,
      LinearMap.BilinForm.apply_toDual_symm_apply, Basis.dualBasis_apply]
  change ∑ i, p (B.dualBasis hB b i) * p (b i) = _
  simp_rw [h, Finset.sum_mul, smul_mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [← mul_smul_comm, ← map_smul]
  rw [← Finset.mul_sum, ← map_sum, b.sum_repr]

theorem casimir_intertwine (S : L ≃ₗ[ℂ] L) (T : Module.End ℂ V)
    (hS : ∀ x y, B (S x) (S y) = B x y)
    (hT : ∀ x, T * p x = p (S x) * T) :
    T * casimir p B hB = casimir p B hB * T := by
  let b := finBasis ℂ L
  have hd : ⇑(B.dualBasis hB (b.map S)) = fun i => S (B.dualBasis hB b i) := by
    apply (LinearMap.BilinForm.dualBasis_eq_iff hB (b.map S) _).mpr
    intro i j
    rw [Basis.map_apply, hS, LinearMap.BilinForm.apply_dualBasis_left]
  conv_lhs => rw [casimir_eq_sum p B hB b]
  conv_rhs => rw [casimir_eq_sum p B hB (b.map S)]
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hd, Basis.map_apply, ← mul_assoc, hT, mul_assoc, hT, mul_assoc]

theorem trace_casimir [FiniteDimensional ℂ V]
    (h : ∀ x y, LinearMap.trace ℂ V (p x * p y) = B x y) :
    LinearMap.trace ℂ V (casimir p B hB) = finrank ℂ L := by
  rw [casimir_eq_sum p B hB (finBasis ℂ L), map_sum]
  simp [h, LinearMap.BilinForm.apply_dualBasis_left]

theorem casimir_mem (N : Submodule ℂ V) (hp : ∀ x v, p x v ∈ N) (v : V) :
    casimir p B hB v ∈ N := by
  rw [casimir_eq_sum p B hB (finBasis ℂ L), LinearMap.sum_apply]
  exact N.sum_mem (fun i _ => hp _ _)

end ComplexFiberBundle.Geometry.HarmonicMetrics
