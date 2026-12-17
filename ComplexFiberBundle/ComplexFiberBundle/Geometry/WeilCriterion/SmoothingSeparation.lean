import ComplexFiberBundle.Geometry.HodgeVariation.CompactRemainderEstimate
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Separation after a smoothing correction, for the higher-rank
Serre pairing in Corollary 3.24. The algebraic test functional need
not be continuous on the space of all representatives. Its pullback
to the Banach space through the correction is continuous. -/

noncomputable section
open Set Metric
open ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

namespace ComplexFiberBundle.Cohomology.SerreDuality

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Any algebraic functional fixed by the transpose of a compact
operator is continuous. This uses the finite-dimensional quotient by
the range of the identity minus the operator. -/
theorem continuous_fixed_dual (K : X →L[ℂ] X) (hk : IsCompactOperator K)
    (f : X →ₗ[ℂ] ℂ) (he : ∀ x, f (K x) = f x) : Continuous f := by
  let D := ContinuousLinearMap.id ℂ X - K
  let R := LinearMap.range D.toLinearMap
  have hc : IsClosed (R : Set X) := by
    apply closed_image D (ContinuousLinearMap.id ℂ X)
    have h : remainder D (ContinuousLinearMap.id ℂ X) = K := by
      ext x
      change x - (x - K x) = K x
      abel
    rwa [h]
  let _ : IsClosed (R : Set X) := hc
  have fin : FiniteDimensional ℂ (X ⧸ R) := by
    obtain ⟨B,hB,hb⟩ := hk.image_closedBall_subset_compact 2
    refine FiniteDimensional.of_isCompact_closedBall ℂ (c := (0 : X ⧸ R))
      (by norm_num : (0:ℝ)<1)
      ((hB.image R.mkQL.continuous).of_isClosed_subset isClosed_closedBall ?_)
    intro y hy
    obtain ⟨x,hx,hx'⟩ := QuotientAddGroup.exists_norm_mk_lt
      (S := R.toAddSubgroup) y (by norm_num : (0:ℝ)<1)
    have hxy : R.mkQL x = y := hx
    have hx₂ : ‖x‖ ≤ 2 := by
      have hy' := mem_closedBall_zero_iff.mp hy
      change ‖x‖ < ‖y‖ + 1 at hx'
      linarith
    refine ⟨K x,hb ⟨x,mem_closedBall_zero_iff.mpr hx₂,rfl⟩,?_⟩
    have hzero : R.mkQL (x - K x) = 0 :=
      (Submodule.Quotient.mk_eq_zero R).mpr ⟨x,rfl⟩
    rw [map_sub,hxy,sub_eq_zero] at hzero
    exact hzero.symm
  have hr : R ≤ LinearMap.ker f := by
    rintro _ ⟨x,rfl⟩
    change f (x - K x) = 0
    rw [map_sub,he,sub_self]
  exact (R.liftQ f hr).continuous_of_finiteDimensional.comp R.mkQL.continuous

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]

/-- A compact correction on the space of continuous data permits a
continuous obstruction functional. The regularity of the correction
is recorded by its sample agreeing modulo the exact subspace, so no
norm or completion is required on the space of smooth sections. -/
theorem smoothing_separation (P : Submodule ℂ Y) (K : X →L[ℂ] X)
    (hk : IsCompactOperator K) (R : X →ₗ[ℂ] Y)
    (hR : ∀ x, R x - R (K x) ∈ P)
    (y : Y) (hy : y ∉ P) :
    ∃ (f : Y →ₗ[ℂ] ℂ) (F : X →L[ℂ] ℂ),
      f y ≠ 0 ∧ P ≤ LinearMap.ker f ∧ ∀ x, F x = f (R x) := by
  obtain ⟨f,hf,hp⟩ := Submodule.exists_le_ker_of_notMem hy
  have hc : Continuous (f.comp R) := by
    apply continuous_fixed_dual K hk
    intro x
    have h : f (R x - R (K x)) = 0 := hp (hR x)
    rw [map_sub,sub_eq_zero] at h
    exact h.symm
  exact ⟨f,⟨f.comp R,hc⟩,hf,hp,fun _ => rfl⟩

end ComplexFiberBundle.Cohomology.SerreDuality
end
