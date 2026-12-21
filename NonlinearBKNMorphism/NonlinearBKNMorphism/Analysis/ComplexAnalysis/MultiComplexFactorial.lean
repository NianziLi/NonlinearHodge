import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Factorial normalization of the multivariable Cauchy estimate -/

namespace NonlinearHodge.PaperGeometry.MultiComplexRegularity

/-- The exponential series at n controls the loss from taking n successive
directional derivatives on concentric balls. -/
theorem pow_div_exp_one_le_factorial (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (by positivity) n
  have hp : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have hexp : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    simpa only [mul_one] using Real.exp_nat_mul 1 n
  rw [hexp, div_le_iff₀ hp] at h
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos _) _), mul_comm]
  exact h

theorem pow_div_factorial_le_exp_one_pow (n : ℕ) :
    (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp 1 ^ n := by
  simpa only [← Real.exp_nat_mul, mul_one] using
    Real.pow_div_factorial_le_exp (x := (n : ℝ)) (by positivity) n

/-- Combine the iterated Cauchy estimate with factorial normalization to
bound the coefficients at radius R/e. -/
theorem cauchy_coefficient_bound {a M R : ℝ} (n : ℕ) (hR : 0 < R) (hM : 0 ≤ M)
    (h : a ≤ M * ((n : ℝ) / R)^n) :
    (n.factorial : ℝ)⁻¹ * a * (R / Real.exp 1)^n ≤ M := by
  have hfac : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have hr : ((n : ℝ) / R) * (R / Real.exp 1) = (n : ℝ) / Real.exp 1 := by
    field_simp
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * (M * ((n : ℝ) / R)^n) * (R / Real.exp 1)^n := by
      gcongr
    _ = M * (((n : ℝ) / R)^n * (R / Real.exp 1)^n / (n.factorial : ℝ)) := by ring
    _ ≤ M * 1 := by
      rw [← mul_pow, hr]
      exact mul_le_mul_of_nonneg_left ((div_le_one hfac).2 (pow_div_exp_one_le_factorial n)) hM
    _ = M := mul_one _

end NonlinearHodge.PaperGeometry.MultiComplexRegularity
