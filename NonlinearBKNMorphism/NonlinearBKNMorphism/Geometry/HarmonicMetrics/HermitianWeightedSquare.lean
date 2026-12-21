import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Filter Matrix
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Frobenius
namespace ComplexFiberBundle.Geometry.HarmonicMetrics

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ}

open scoped MatrixOrder in
private lemma psd_square {A : Matrix (Fin n) (Fin n) ℂ} (ha : A.PosDef) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, U.IsHermitian ∧ U * U = A :=
  ⟨CFC.sqrt A, (CFC.sqrt_nonneg A).posSemidef.isHermitian,
    by rw [← sq]; exact CFC.sq_sqrt A ha.posSemidef.nonneg⟩

private lemma weighted_factor {R H : Matrix (Fin n) (Fin n) ℂ} (hr : R.PosDef) (hh : H.PosDef) (D : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, (R * Dᴴ * H * D).trace = (Uᴴ * U).trace ∧ (U = 0 ↔ D = 0) := by
  obtain ⟨X,hX,ex⟩ := psd_square hr
  obtain ⟨Y,hY,ey⟩ := psd_square hh
  refine ⟨Y * D * X,?_,?_⟩
  · rw [← ex,← ey,conjTranspose_mul,conjTranspose_mul,hX.eq,hY.eq]
    calc
      _ = (X * (X * Dᴴ * Y * Y * D)).trace := by simp only [mul_assoc]
      _ = (X * Dᴴ * Y * Y * D * X).trace := trace_mul_comm _ _
      _ = _ := by simp only [mul_assoc]
  · constructor
    · intro hz
      apply hh.isUnit.mul_right_inj.mp
      apply hr.isUnit.mul_left_inj.mp
      rw [mul_zero,zero_mul,← ex,← ey]
      calc
        Y * Y * D * (X * X) = Y * (Y * D * X) * X := by simp only [mul_assoc]
        _ = 0 := by rw [hz,mul_zero,zero_mul]
    · intro hz
      rw [hz,mul_zero,zero_mul]

/-- Positivity of the Hilbert–Schmidt square with two metric factors. -/
theorem weightedSquare_nonneg {R H : Matrix (Fin n) (Fin n) ℂ} (hr : R.PosDef) (hh : H.PosDef) (D : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ (R * Dᴴ * H * D).trace.re := by
  obtain ⟨U,he,_⟩ := weighted_factor hr hh D
  rw [he]
  exact (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self U).trace_nonneg).1

/-- Vanishing detects the zero map even if the two metrics differ. -/
theorem weightedSquare_eq_zero {R H : Matrix (Fin n) (Fin n) ℂ} (hr : R.PosDef) (hh : H.PosDef) (D : Matrix (Fin n) (Fin n) ℂ) :
    (R * Dᴴ * H * D).trace.re = 0 ↔ D = 0 := by
  obtain ⟨U,he,hz⟩ := weighted_factor hr hh D
  have hi := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self U).trace_nonneg).2
  rw [he,← hz,← trace_conjTranspose_mul_self_eq_zero_iff]
  exact ⟨fun h => Complex.ext h hi.symm, fun h => congrArg Complex.re h⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {H R : E → Matrix (Fin n) (Fin n) ℂ}

lemma hermitian_fderiv (hpos : ∀ᶠ y in 𝓝 x, (H y).PosDef) (v : E) :
    (fderiv ℝ H x v)ᴴ = fderiv ℝ H x v := by
  have he : (fun y => star (H y)) =ᶠ[𝓝 x] H :=
    hpos.mono fun _ hy => hy.isHermitian.eq
  exact DFunLike.congr_fun ((fderiv_star (𝕜:=ℝ) (f:=H) (x:=x)).symm.trans he.fderiv_eq) v

/-- The logarithmic derivative is self-adjoint for its own metric. -/
theorem B_selfAdjoint (hpos : ∀ᶠ y in 𝓝 x, (H y).PosDef) (hR : H x * R x = 1)
    (_h : DifferentiableAt ℝ H x) (v : E) :
    (R x * fderiv ℝ H x v)ᴴ * H x = H x * (R x * fderiv ℝ H x v) := by
  have hi : (R x)ᴴ * H x = 1 := by
    have e := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => Aᴴ) hR
    change (H x * R x)ᴴ = (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ at e
    rw [conjTranspose_mul,hpos.self_of_nhds.isHermitian.eq,conjTranspose_one] at e
    exact e
  rw [conjTranspose_mul,hermitian_fderiv hpos,mul_assoc,hi,mul_one,← mul_assoc,hR,one_mul]

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
