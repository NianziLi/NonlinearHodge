import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hessian estimate for the cutoff in §5

The fourth power of the base cutoff leaves a factor of its square in the
horizontal error. All derivatives are real Fréchet derivatives. No sign
or nonvanishing hypothesis on the cutoff is needed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations

open scoped ContDiff Topology RealInnerProductSpace
open Filter

variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem normSqCutoff_deriv (r : B → ℝ) (x : B) (z : E) (a : B) (b : E)
    (hr : DifferentiableAt ℝ r x) :
    fderiv ℝ (fun p : B × E => r p.1 ^ 4 * ‖p.2‖ ^ 2) (x,z) (a,b) =
      4 * r x ^ 3 * fderiv ℝ r x a * ‖z‖ ^ 2 + r x ^ 4 * (2 * ⟪z,b⟫) := by
  have h := ((hr.hasFDerivAt.comp (x,z) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,z)))).pow 4).fun_mul
    hasFDerivAt_snd.norm_sq
  refine (DFunLike.congr_fun h.fderiv (a,b)).trans ?_
  simp
  ring

/-- The diagonal of the real Hessian, retaining the mixed derivative. -/
theorem normSqCutoff_hessian (r : B → ℝ) (x : B) (z : E) (a : B) (b : E)
    (hr : ContDiffAt ℝ ∞ r x) :
    fderiv ℝ (fderiv ℝ (fun p : B × E => r p.1 ^ 4 * ‖p.2‖ ^ 2)) (x,z) (a,b) (a,b) =
      12 * r x ^ 2 * (fderiv ℝ r x a) ^ 2 * ‖z‖ ^ 2 +
      4 * r x ^ 3 * fderiv ℝ (fderiv ℝ r) x a a * ‖z‖ ^ 2 +
      16 * r x ^ 3 * fderiv ℝ r x a * ⟪z,b⟫ + 2 * r x ^ 4 * ‖b‖ ^ 2 := by
  let F := fun p : B × E => r p.1 ^ 4 * ‖p.2‖ ^ 2
  have hF : ContDiffAt ℝ ∞ F (x,z) :=
    ((hr.comp (x,z) contDiffAt_fst).pow 4).mul (contDiffAt_snd.norm_sq ℝ)
  have hd := (hF.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have h₁ := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (a,b) (x,z))
  have he : (fun p => fderiv ℝ F p (a,b)) =ᶠ[𝓝 (x,z)]
      fun p => 4 * r p.1 ^ 3 * fderiv ℝ r p.1 a * ‖p.2‖ ^ 2 +
        r p.1 ^ 4 * (2 * ⟪p.2,b⟫) := by
    have hg := (hr.of_le (m := 1) (by simp)).eventually (by simp)
    filter_upwards [(continuousAt_fst (p := (x,z))).eventually hg] with p hp
    exact normSqCutoff_deriv r p.1 p.2 a b (hp.differentiableAt one_ne_zero)
  have hr' := hr.differentiableAt (by simp)
  have h₀ := hr'.hasFDerivAt.comp (x,z) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,z)))
  have hdr := (hr.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have ha := (hdr.hasFDerivAt.comp (x,z) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,z)))).clm_apply
    (hasFDerivAt_const a (x,z))
  have hb := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,z))).inner ℝ (hasFDerivAt_const b (x,z))
  have h₂ := ((((h₀.pow 3).const_mul 4).fun_mul ha).fun_mul hasFDerivAt_snd.norm_sq).fun_add
    ((h₀.pow 4).fun_mul (hb.const_mul 2))
  have h := DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq he)) (a,b)
  simp at h
  rw [show fderiv ℝ (fderiv ℝ F) (x,z) (a,b) (a,b) = _ from h]
  ring

/-- Absorb the mixed term with one copy of the positive fiber term. -/
private theorem normSqCutoff_bound (r d h c A B Z m l : ℝ)
    (hd : |d| ≤ m * A) (hh : |h| ≤ l * A * A) (hc : |c| ≤ Z * B) :
    r ^ 4 * B ^ 2 - (4 * |r| * l + 64 * m ^ 2) * r ^ 2 * Z ^ 2 * A ^ 2 ≤
      12 * r ^ 2 * d ^ 2 * Z ^ 2 + 4 * r ^ 3 * h * Z ^ 2 +
      16 * r ^ 3 * d * c + 2 * r ^ 4 * B ^ 2 := by
  have h₀ : -(|r| * (l * A * A)) ≤ r * h := by
    refine le_trans (b := -|r * h|) ?_ (neg_abs_le _)
    rw [abs_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hh (abs_nonneg _))
  have h₁ : -(|r| * |d| * (Z * B)) ≤ r * d * c := by
    refine le_trans (b := -|r * d * c|) ?_ (neg_abs_le _)
    rw [abs_mul, abs_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hc (by positivity))
  have h₂ := mul_nonneg (sq_nonneg r) (sq_nonneg (|r| * B - 8 * |d| * Z))
  rw [sub_sq, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs] at h₂
  have h₃ := pow_le_pow_left₀ (abs_nonneg d) hd 2
  rw [sq_abs, mul_pow] at h₃
  linarith only [h₂, mul_le_mul_of_nonneg_left h₀ (show 0 ≤ r ^ 2 * Z ^ 2 by positivity),
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg r),
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ r ^ 2 * Z ^ 2 by positivity),
    show 0 ≤ r ^ 2 * d ^ 2 * Z ^ 2 by positivity]

/-- Lower bound for the real Hessian of `r(x)^4 ‖z‖²`, including the
zero set of the cutoff. -/
theorem normSqCutoff_hessian_lower (r : B → ℝ) (x : B) (z : E) (a : B) (b : E)
    (hr : ContDiffAt ℝ ∞ r x) :
    fderiv ℝ (fderiv ℝ (fun p : B × E => r p.1 ^ 4 * ‖p.2‖ ^ 2)) (x,z) (a,b) (a,b) ≥
      r x ^ 4 * ‖b‖ ^ 2 - (4 * |r x| * ‖fderiv ℝ (fderiv ℝ r) x‖ +
        64 * ‖fderiv ℝ r x‖ ^ 2) * r x ^ 2 * ‖z‖ ^ 2 * ‖a‖ ^ 2 := by
  rw [normSqCutoff_hessian r x z a b hr]
  exact normSqCutoff_bound _ _ _ _ _ _ _ _ _
    (by simpa only [Real.norm_eq_abs] using (fderiv ℝ r x).le_opNorm a)
    (by simpa only [Real.norm_eq_abs] using (fderiv ℝ (fderiv ℝ r) x).le_opNorm₂ a a)
    (abs_real_inner_le_norm z b)

end NonlinearBKNMorphism.Subfibrations
