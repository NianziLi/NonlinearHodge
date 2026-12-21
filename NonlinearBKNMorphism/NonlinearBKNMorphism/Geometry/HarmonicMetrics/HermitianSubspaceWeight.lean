import NonlinearBKNMorphism.Geometry.HarmonicMetrics.MatrixReductionForm
import Batteries.Tactic.OpenPrivate

noncomputable section
open Matrix
open scoped ComplexOrder
namespace ComplexFiberBundle.Geometry.HarmonicMetrics

open private psd_square from NonlinearBKNMorphism.Geometry.HarmonicMetrics.HermitianWeightedSquare

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n r : ℕ}

/-- The metric on a subspace in the frame given by the columns of C. -/
def subGram (H : HMat n) (C : Matrix (Fin n) (Fin r) ℂ) : HMat r := Cᴴ * H * C

/-- The H-orthogonal projector onto the column space of C. -/
def subProjection (H : HMat n) (C : Matrix (Fin n) (Fin r) ℂ) : HMat n :=
  C * (subGram H C)⁻¹ * Cᴴ * H

variable {H B : HMat n} {C : Matrix (Fin n) (Fin r) ℂ}

theorem subGram_posDef (hC : Function.Injective C.mulVec) (hH : H.PosDef) :
    (subGram H C).PosDef := hH.conjTranspose_mul_mul_same hC

theorem subProjection_mul (hC : Function.Injective C.mulVec) (hH : H.PosDef) :
    subProjection H C * C = C := by
  have hg := (subGram H C).isUnit_iff_isUnit_det.mp (subGram_posDef hC hH).isUnit
  unfold subProjection
  rw [Matrix.mul_assoc _ H C, Matrix.mul_assoc _ Cᴴ (H * C), ← Matrix.mul_assoc Cᴴ H C]
  exact Matrix.nonsing_inv_mul_cancel_right _ C hg

theorem subProjection_sq (hC : Function.Injective C.mulVec) (hH : H.PosDef) :
    (subProjection H C)^2 = subProjection H C := by
  rw [sq]
  change subProjection H C * (C * (subGram H C)⁻¹ * Cᴴ * H) = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, subProjection_mul hC hH]
  rfl

theorem subProjection_adjoint (hC : Function.Injective C.mulVec) (hH : H.PosDef) :
    (subProjection H C)ᴴ * H = H * subProjection H C := by
  simp only [subProjection, conjTranspose_mul, conjTranspose_conjTranspose,
    hH.isHermitian.eq, (subGram_posDef hC hH).inv.isHermitian.eq, Matrix.mul_assoc]

theorem subProjection_frame {L : HMat r} (hL : IsUnit L) :
    subProjection H (C * L) = subProjection H C := by
  have e : subGram H (C * L) = Lᴴ * subGram H C * L := by
    simp only [subGram, conjTranspose_mul, Matrix.mul_assoc]
  have hi : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv _ (L.isUnit_iff_isUnit_det.mp hL)
  have hci : (Lᴴ)⁻¹ * Lᴴ = 1 := by
    rw [← Matrix.conjTranspose_nonsing_inv, ← conjTranspose_mul, hi, conjTranspose_one]
  unfold subProjection
  rw [e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, conjTranspose_mul]
  calc
    _ = C * (L * L⁻¹) * (subGram H C)⁻¹ * ((Lᴴ)⁻¹ * Lᴴ) * Cᴴ * H := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [hi,hci,Matrix.mul_one,Matrix.mul_one]

theorem subProjection_covariant {H' U V : HMat n} {L : HMat r}
    (he : H' = Uᴴ * H * U) (hvu : V * U = 1) (hc : U * C = C * L) (hl : IsUnit L) :
    subProjection H' C = V * subProjection H C * U := by
  have e : subGram (Uᴴ * H * U) C = subGram H (U * C) := by
    simp only [subGram, conjTranspose_mul, Matrix.mul_assoc]
  rw [he, ← subProjection_frame (H := H) (C := C) hl, ← hc]
  unfold subProjection
  rw [e, conjTranspose_mul]
  simp only [← Matrix.mul_assoc, hvu, Matrix.one_mul]

/-- Hilbert-Schmidt positivity for maps between spaces of different dimensions. -/
theorem rectangular_weighted_square {R : HMat r} (hr : R.PosDef) (hh : H.PosDef)
    (D : Matrix (Fin n) (Fin r) ℂ) :
    0 ≤ (R * Dᴴ * H * D).trace.re ∧ ((R * Dᴴ * H * D).trace.re = 0 ↔ D = 0) := by
  obtain ⟨X,hX,ex⟩ := psd_square hr
  obtain ⟨Y,hY,ey⟩ := psd_square hh
  let U := Y * D * X
  have he : (R * Dᴴ * H * D).trace = (Uᴴ * U).trace := by
    unfold U
    rw [← ex, ← ey, conjTranspose_mul, conjTranspose_mul, hX.eq, hY.eq]
    calc
      _ = (X * (X * Dᴴ * Y * Y * D)).trace := by simp only [Matrix.mul_assoc]
      _ = (X * Dᴴ * Y * Y * D * X).trace := trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have hz : U = 0 ↔ D = 0 := by
    constructor
    · intro hu
      let _ := hh.isUnit.invertible
      let _ := hr.isUnit.invertible
      apply (Matrix.mul_right_inj_of_invertible H).mp
      apply (Matrix.mul_left_inj_of_invertible R).mp
      rw [Matrix.mul_zero, Matrix.zero_mul, ← ex, ← ey]
      calc
        Y * Y * D * (X * X) = Y * U * X := by simp only [U, Matrix.mul_assoc]
        _ = 0 := by rw [hu, Matrix.mul_zero, Matrix.zero_mul]
    · intro h
      unfold U
      rw [h,Matrix.mul_zero,Matrix.zero_mul]
  obtain ⟨hh₁,hh₂⟩ := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self U).trace_nonneg
  rw [he]
  refine ⟨hh₁,?_⟩
  rw [← hz, ← trace_conjTranspose_mul_self_eq_zero_iff]
  exact ⟨fun h => Complex.ext h hh₂.symm, fun h => congrArg Complex.re h⟩

theorem subProjection_trace_eq (hC : Function.Injective C.mulVec) (hH : H.PosDef)
    (hB : Bᴴ * H = H * B) :
    let P := subProjection H C
    let X : Matrix (Fin n) (Fin r) ℂ := (1-P) * B * C
    (P * B * (1-P) * B).trace = ((subGram H C)⁻¹ * Xᴴ * H * X).trace := by
  let P := subProjection H C
  let Q := 1-P
  let X := Q * B * C
  have hQ : Qᴴ * H = H * Q := by
    unfold Q P
    rw [conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,
      subProjection_adjoint hC hH,Matrix.one_mul,Matrix.mul_one]
  have hq : Q * Q = Q := by
    have he : P * P = P := (sq P).symm.trans (subProjection_sq hC hH)
    unfold Q
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, he, sub_self, sub_zero]
  have hx : Xᴴ * H * X = Cᴴ * H * B * Q * B * C := by
    calc
      _ = Cᴴ * Bᴴ * (Qᴴ * H) * Q * B * C := by
        simp only [X,conjTranspose_mul,Matrix.mul_assoc]
      _ = Cᴴ * (Bᴴ * H) * (Q * Q) * B * C := by
        rw [hQ]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hB, hq]; simp only [Matrix.mul_assoc]
  change (P * B * Q * B).trace = ((subGram H C)⁻¹ * Xᴴ * H * X).trace
  calc
    _ = (C * ((subGram H C)⁻¹ * Cᴴ * H * B * Q * B)).trace := by
      simp only [P,subProjection,Matrix.mul_assoc]
    _ = ((subGram H C)⁻¹ * Cᴴ * H * B * Q * B * C).trace := trace_mul_comm _ _
    _ = ((subGram H C)⁻¹ * (Xᴴ * H * X)).trace := by rw [hx]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem subProjection_trace_nonneg (hC : Function.Injective C.mulVec) (hH : H.PosDef)
    (hB : Bᴴ * H = H * B) :
    0 ≤ (subProjection H C * B * (1 - subProjection H C) * B).trace.re := by
  rw [subProjection_trace_eq hC hH hB]
  exact (rectangular_weighted_square (subGram_posDef hC hH).inv hH _).1

theorem subProjection_trace_zero (hC : Function.Injective C.mulVec) (hH : H.PosDef)
    (hB : Bᴴ * H = H * B) :
    (subProjection H C * B * (1 - subProjection H C) * B).trace.re = 0 ↔
      (1 - subProjection H C) * B * C = 0 := by
  rw [subProjection_trace_eq hC hH hB]
  exact (rectangular_weighted_square (subGram_posDef hC hH).inv hH _).2

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
