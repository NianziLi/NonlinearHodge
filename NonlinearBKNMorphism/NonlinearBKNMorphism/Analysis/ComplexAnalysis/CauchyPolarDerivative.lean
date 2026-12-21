import NonlinearBKNMorphism.Analysis.ComplexAnalysis.CauchyKernel
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The Cauchy kernel and radial and angular derivatives -/

noncomputable section

open Complex ComplexConjugate

namespace NonlinearHodge.PaperGeometry.CauchyTransform

def direction (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * I)

def rayPullback (g : ℂ → ℂ) (z : ℂ) (r θ : ℝ) : ℂ :=
  g (z - (r : ℂ) * direction θ)

theorem polar_eq_direction (r θ : ℝ) :
    Complex.polarCoord.symm (r,θ) = (r : ℂ) * direction θ := by
  rw [Complex.polarCoord_symm_apply, direction, Complex.exp_mul_I]
  simp

theorem radial_derivative (g : ℂ → ℂ) (z : ℂ) (r θ : ℝ)
    (smooth : DifferentiableAt ℝ g (z - (r : ℂ) * direction θ)) :
    HasDerivAt (fun w => rayPullback g z w θ)
      (-(fderiv ℝ g (z - (r : ℂ) * direction θ)) (direction θ)) r := by
  have hd : HasDerivAt (fun w : ℂ => z - w * direction θ) (-direction θ) (r : ℂ) := by
    simpa only [zero_sub] using! (hasDerivAt_const (r : ℂ) z).sub (hasDerivAt_mul_const (direction θ))
  have h := smooth.hasFDerivAt.comp_hasDerivAt r hd.comp_ofReal
  simpa only [rayPullback, map_neg] using! h

theorem angular_derivative (g : ℂ → ℂ) (z : ℂ) (r θ : ℝ)
    (smooth : DifferentiableAt ℝ g (z - (r : ℂ) * direction θ)) :
    HasDerivAt (fun w => rayPullback g z r w)
      (-(r • (fderiv ℝ g (z - (r : ℂ) * direction θ)) (I * direction θ))) θ := by
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp (w * I))
      (direction θ * I) (θ : ℂ) := by
    exact (hasDerivAt_mul_const I).cexp
  have hd := (hasDerivAt_const θ z).sub (hexp.comp_ofReal.const_mul (r : ℂ))
  have hh := smooth.hasFDerivAt.comp_hasDerivAt θ hd
  change HasDerivAt (fun w => rayPullback g z r w)
    ((fderiv ℝ g _) (0 - (r : ℂ) * (direction θ * I))) θ at hh
  have hei : (r : ℂ) * (I * direction θ) = r • (I * direction θ) := Complex.real_smul.symm
  rw [zero_sub, map_neg, mul_comm (direction θ) I, hei, map_smul] at hh
  exact hh

/-- Cancellation of the kernel singularity with the radial Jacobian.
The remaining derivatives are exactly those of the translated pullback
of the test function along a ray. -/
theorem weighted_kernel_dbar (g : ℂ → ℂ) (z : ℂ) (r θ : ℝ) (hr : 0 < r)
    (smooth : DifferentiableAt ℝ g (z - (r : ℂ) * direction θ)) :
    (r : ℂ) * (cauchyKernel ((r : ℂ) * direction θ) *
      LocalDolbeault.dbar g (z - (r : ℂ) * direction θ) 1) =
    -((2 : ℂ) * (Real.pi : ℂ))⁻¹ *
      (deriv (fun w => rayPullback g z w θ) r +
        I * (r : ℂ)⁻¹ * deriv (fun w => rayPullback g z r w) θ) := by
  let D := fderiv ℝ g (z - (r : ℂ) * direction θ)
  have hdir : ‖direction θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hnon : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs := LocalDolbeault.antiPart_smul D (direction θ) 1
  simp only [smul_eq_mul, mul_one] at hs
  have hk : (r : ℂ) * cauchyKernel ((r : ℂ) * direction θ) =
      (Real.pi : ℂ)⁻¹ * conj (direction θ) := by
    rw [cauchyKernel, mul_inv_rev, mul_inv_rev]
    calc
      _ = (r : ℂ) * (r : ℂ)⁻¹ * (direction θ)⁻¹ * (Real.pi : ℂ)⁻¹ := by ring
      _ = _ := by rw [mul_inv_cancel₀ hnon, one_mul, Complex.inv_eq_conj hdir, mul_comm]
  rw [← mul_assoc, hk]
  change (Real.pi : ℂ)⁻¹ * conj (direction θ) * LocalDolbeault.antiPart D 1 = _
  rw [mul_assoc, ← hs, LocalDolbeault.antiPart_apply, (radial_derivative g z r θ smooth).deriv,
    (angular_derivative g z r θ smooth).deriv, Complex.real_smul]
  change (Real.pi : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * (D (direction θ) + I * D (I * direction θ))) =
    -((2 : ℂ) * (Real.pi : ℂ))⁻¹ *
      (-(D (direction θ)) + I * (r : ℂ)⁻¹ * -((r : ℂ) * D (I * direction θ)))
  have hc (d : ℂ) : I * (r : ℂ)⁻¹ * -((r : ℂ) * d) = -(I * d) := by
    calc
      _ = ((r : ℂ)⁻¹ * (r : ℂ)) * -(I * d) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hnon, one_mul]
  rw [hc, mul_inv_rev]
  ring

end NonlinearHodge.PaperGeometry.CauchyTransform
