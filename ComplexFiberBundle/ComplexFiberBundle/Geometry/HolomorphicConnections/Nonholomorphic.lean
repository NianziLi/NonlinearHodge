import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The coordinate obstruction in Example 3.4

Li–Sheng, arXiv:2602.13838v3, §3. This file verifies the formulas for
the change of fiber coordinate and its inverse on the disk. It proves, for
every base point of the disk, that the displayed horizontal coefficient
fails to be complex differentiable at every point of that fiber.
Passing from these coordinate statements to a flat Ehresmann connection
requires the geometric pushforward of the product connection.
-/

noncomputable section

namespace NonlinearHodge.PaperGeometry.Nonholomorphic

open Complex ComplexConjugate

/-- The real denominator, embedded in the complex numbers. -/
def denominator (s : ℂ) : ℂ := ((1 - Complex.normSq s : ℝ) : ℂ)

private theorem denominator_ne_zero {s : ℂ} (hs : ‖s‖ < 1) : denominator s ≠ 0 := by
  have hs' : Complex.normSq s < 1 := by
    rw [Complex.normSq_eq_norm_sq, sq_lt_one_iff_abs_lt_one, abs_of_nonneg (norm_nonneg s)]
    exact hs
  change ((1 - Complex.normSq s : ℝ) : ℂ) ≠ 0
  exact_mod_cast (sub_ne_zero.mpr (ne_of_gt hs'))

private theorem denominator_eq (s : ℂ) : denominator s = 1 - s * conj s := by
  simp [denominator, Complex.mul_conj]

@[simp] private theorem conj_denominator (s : ℂ) : conj (denominator s) = denominator s := by
  simp [denominator]

/-- The fiber component of Φ. -/
def shear (s w : ℂ) : ℂ := w + s * conj w

/-- The fiber component of the displayed inverse of Φ. -/
def unshear (s z : ℂ) : ℂ := (z - s * conj z) / denominator s

theorem unshear_shear {s : ℂ} (hs : ‖s‖ < 1) (w : ℂ) : unshear s (shear s w) = w := by
  apply (div_eq_iff (denominator_ne_zero hs)).2
  rw [denominator_eq]
  simp only [shear, map_add, map_mul, Complex.conj_conj]
  ring

theorem shear_unshear {s : ℂ} (hs : ‖s‖ < 1) (z : ℂ) : shear s (unshear s z) = z := by
  simp only [shear, unshear, map_div₀, map_sub, map_mul, Complex.conj_conj, conj_denominator]
  field_simp [denominator_ne_zero hs]
  rw [denominator_eq]
  ring

/-- The coefficient of ∂_z in the horizontal lift H_s. -/
def coefficient (s z : ℂ) : ℂ := (conj z - conj s * z) / denominator s

theorem coefficient_zero (z : ℂ) : coefficient 0 z = conj z := by
  simp [coefficient, denominator]

/-- Changing from the flat coordinate w to z gives exactly the vertical
coefficient appearing in H_s. -/
theorem coefficient_shear {s : ℂ} (hs : ‖s‖ < 1) (w : ℂ) :
    coefficient s (shear s w) = conj w := by
  apply (div_eq_iff (denominator_ne_zero hs)).2
  rw [denominator_eq]
  simp only [shear, map_add, map_mul, Complex.conj_conj]
  ring

/-- The image of a constant-w horizontal section has the slope A(s,z). -/
theorem horizontal_derivative {s : ℂ} (hs : ‖s‖ < 1) (w : ℂ) :
    HasDerivAt (fun t => shear t w) (coefficient s (shear s w)) s := by
  rw [coefficient_shear hs]
  simpa [shear] using ((hasDerivAt_id s).mul_const (conj w)).const_add w

/-- A hypothetical complex derivative of conjugation would be a complex-linear
map with values 1 at 1 and −i at i. -/
theorem conj_not_differentiableAt (z : ℂ) : ¬ DifferentiableAt ℂ conj z := by
  intro h
  have realDerivative : fderiv ℝ conj z = (conjCLE : ℂ →L[ℝ] ℂ) := conjCLE.fderiv
  obtain ⟨L, hL⟩ := (differentiableAt_iff_restrictScalars ℝ conjCLE.differentiableAt).1 h
  have hL' : L.restrictScalars ℝ = (conjCLE : ℂ →L[ℝ] ℂ) := hL.trans realDerivative
  have happ (t : ℂ) : L t = conj t := congrArg (fun (M : ℂ →L[ℝ] ℂ) => M t) hL'
  have hi : (-I : ℂ) = I := by
    simpa [smul_eq_mul, happ] using L.map_smul I (1 : ℂ)
  have him := congrArg Complex.im hi
  norm_num at him

/-- Undoing the nonzero scalar and restoring the complex-linear term would
make conjugation complex differentiable. -/
theorem coefficient_not_differentiableAt {s : ℂ} (hs : ‖s‖ < 1) (z : ℂ) :
    ¬ DifferentiableAt ℂ (coefficient s) z := by
  intro h
  apply conj_not_differentiableAt z
  have eq : (fun t : ℂ => coefficient s t * denominator s + conj s * t) = conj := by
    funext t
    simp [coefficient, div_mul_cancel₀ _ (denominator_ne_zero hs)]
  rw [← eq]
  exact (h.mul_const (denominator s)).add (differentiableAt_id.const_mul (conj s))

end NonlinearHodge.PaperGeometry.Nonholomorphic
