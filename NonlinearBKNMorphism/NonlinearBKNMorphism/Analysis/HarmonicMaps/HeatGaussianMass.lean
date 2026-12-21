import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatGaussianKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem kernel_nonneg (t : ℝ) (x : E) : 0 ≤ kernel t x := by
  unfold kernel
  positivity

/-- Diffusion at time t rescales lengths by √t. -/
theorem kernel_scale {t : ℝ} (ht : 0 < t) (x : E) :
    kernel t (Real.sqrt t • x) =
      (Real.sqrt t)⁻¹ ^ Module.finrank ℝ E * kernel 1 x := by
  have he : -‖Real.sqrt t • x‖ ^ 2 / (4*t) = -‖x‖ ^ 2 / (4*1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt ht.le]
    field_simp
  unfold kernel
  rw [he,Real.sqrt_mul (show 0 ≤ 4 * Real.pi by positivity),mul_inv_rev,mul_pow,
    mul_assoc,mul_one (4 * Real.pi)]

variable [MeasurableSpace E] [BorelSpace E]

private lemma gaussian_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E => Real.exp (-b * ‖x‖ ^ 2)) := by
  by_contra h
  have he := integral_undef h
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb] at he
  exact (ne_of_gt (by positivity)) he

private lemma exponent_eq (t r : ℝ) : -r ^ 2 / (4*t) = -(4*t)⁻¹ * r ^ 2 := by
  rw [div_eq_mul_inv,neg_mul,neg_mul,mul_comm]

theorem kernel_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (kernel t : E → ℝ) := by
  unfold kernel
  simp_rw [exponent_eq]
  exact (gaussian_integrable (b := (4*t)⁻¹) (by positivity)).const_mul _

/-- The exact normalization also holds in dimension zero. -/
theorem kernel_mass {t : ℝ} (ht : 0 < t) :
    (∫ x : E, kernel t x) = 1 := by
  let n := Module.finrank ℝ E
  have hp : 0 < 4 * Real.pi * t := by positivity
  have he : Real.pi / (4*t)⁻¹ = 4 * Real.pi * t := by rw [div_inv_eq_mul]; ring
  unfold kernel
  simp_rw [exponent_eq]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm
    (show 0 < (4*t)⁻¹ by positivity), he]
  rw [show (n : ℝ) / 2 = 1 / 2 * (n : ℝ) by ring,
    Real.rpow_mul_natCast hp.le, ← Real.sqrt_eq_rpow, ← mul_pow,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hp).ne', one_pow]

/-- A polynomial weight can be absorbed by halving the Gaussian decay. -/
private lemma moment_bound {r b : ℝ} (hr : 0 ≤ r) (hb : 0 < b) (n : ℕ) :
    r^n * Real.exp (-b * r^2) ≤
      Real.exp ((n : ℝ)^2 / (2*b)) * Real.exp (-(b/2) * r^2) := by
  have h : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr h n) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  field_simp
  nlinarith [sq_nonneg ((n : ℝ) - b*r)]

/-- All nonnegative integer moments are finite. -/
theorem kernel_moment (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : E => ‖x‖^n * kernel t x) := by
  let b := (4*t)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have hw : Integrable (fun x : E => ‖x‖^n * Real.exp (-b * ‖x‖ ^ 2)) := by
    refine ((gaussian_integrable (E := E) (half_pos hb)).const_mul
      (Real.exp ((n : ℝ)^2 / (2*b)))).mono_nonneg ?_ ?_ ?_
    · exact (show Continuous (fun x : E => ‖x‖^n * Real.exp (-b * ‖x‖ ^ 2)) by
        fun_prop).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by positivity
    · exact Filter.Eventually.of_forall fun x => moment_bound (norm_nonneg x) hb n
  have he (x : E) : ‖x‖^n * kernel t x =
      (Real.sqrt (4 * Real.pi * t))⁻¹ ^ Module.finrank ℝ E *
      (‖x‖^n * Real.exp (-b * ‖x‖ ^ 2)) := by
    rw [kernel, exponent_eq, mul_left_comm]
  simp_rw [he]
  exact hw.const_mul _


end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
