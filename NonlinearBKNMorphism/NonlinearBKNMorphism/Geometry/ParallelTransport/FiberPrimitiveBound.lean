import NonlinearBKNMorphism.Analysis.ComplexAnalysis.CauchyGreenPrimitive
import Mathlib.Tactic.Ring

/-! # Linearity and the disk estimate for the Cauchy–Green primitive -/

noncomputable section
open Complex Set MeasureTheory
open scoped ComplexConjugate Interval
namespace NonlinearHodge.PaperGeometry.CauchyGreen

private def sample (f : ℂ → ℂ) (z : ℂ) (r θ : ℝ) : ℂ :=
  conj (Complex.exp (θ * I)) * f (circleMap z r θ)

private def angular (f : ℂ → ℂ) (z : ℂ) (r : ℝ) : ℂ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), sample f z r θ

private theorem continuous_sample {f : ℂ → ℂ} (hf : Continuous f) (z : ℂ) :
    Continuous (Function.uncurry (sample f z)) := by
  unfold Function.uncurry sample circleMap
  fun_prop

private theorem continuous_angular {f : ℂ → ℂ} (hf : Continuous f) (z : ℂ) :
    Continuous (angular f z) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (continuous_sample hf z) _ _

private theorem angular_sub {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) (z : ℂ) (r : ℝ) :
    angular (fun w => f w - g w) z r = angular f z r - angular g z r := by
  have cont {u : ℂ → ℂ} (hu : Continuous u) : Continuous (sample u z r) :=
    (continuous_sample hu z).uncurry_left r
  unfold angular
  rw [← intervalIntegral.integral_sub
    ((cont hf).intervalIntegrable _ _) ((cont hg).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro θ _
  exact mul_sub _ _ _

theorem primitive_sub {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) (R : ℝ) (z : ℂ) :
    primitive (fun w => f w - g w) R z = primitive f R z - primitive g R z := by
  let c := -(Real.pi : ℂ)⁻¹
  change c * (∫ r in (0 : ℝ)..R, angular (fun w => f w - g w) z r) =
    c * (∫ r in (0 : ℝ)..R, angular f z r) - c * (∫ r in (0 : ℝ)..R, angular g z r)
  rw [← mul_sub, ← intervalIntegral.integral_sub
    ((continuous_angular hf z).intervalIntegrable _ _)
    ((continuous_angular hg z).intervalIntegrable _ _)]
  rw [funext (angular_sub hf hg z)]

theorem primitive_smul {f : ℂ → ℂ} (a : ℂ) (R : ℝ) (z : ℂ) :
    primitive (fun w => a • f w) R z = a • primitive f R z := by
  have h (r : ℝ) : angular (fun w => a • f w) z r = a * angular f z r := by
    unfold angular
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    exact mul_left_comm _ a _
  let c := -(Real.pi : ℂ)⁻¹
  change c * (∫ r in (0 : ℝ)..R, angular (fun w => a • f w) z r) =
    a * (c * (∫ r in (0 : ℝ)..R, angular f z r))
  rw [funext h, intervalIntegral.integral_const_mul]
  exact mul_left_comm _ _ _

theorem primitive_add {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) (R : ℝ) (z : ℂ) :
    primitive (fun w => f w + g w) R z = primitive f R z + primitive g R z := by
  have hn : primitive (fun w => -g w) R z = -primitive g R z := by
    simpa using primitive_smul (f := g) (-1) R z
  have hneg : Continuous (fun w => -g w) := hg.neg
  have hh := primitive_sub hf hneg R z
  rw [hn] at hh
  simpa only [sub_neg_eq_add] using hh

/-- The bound only uses values in the closed disk about the evaluation point. -/
theorem primitive_norm {R M : ℝ} {f : ℂ → ℂ} {z : ℂ} (hr : 0 ≤ R)
    (h : ∀ w : ℂ, ‖w - z‖ ≤ R → ‖f w‖ ≤ M) :
    ‖primitive f R z‖ ≤ 2 * R * M := by
  have ha (r : ℝ) (hr' : r ∈ Ι (0 : ℝ) R) : ‖angular f z r‖ ≤ M * (2 * Real.pi) := by
    rw [uIoc_of_le hr] at hr'
    have b (θ : ℝ) : ‖sample f z r θ‖ ≤ M := by
      have hs : dist (circleMap z r θ) z = r := circleMap_mem_sphere z hr'.1.le θ
      rw [sample, norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact h _ (by rw [← dist_eq_norm, hs]; exact hr'.2)
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 2 * Real.pi) (fun θ _ => b θ)
    rw [sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hh
    exact hh
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const ha
  rw [sub_zero, abs_of_nonneg hr] at hh
  change ‖-(Real.pi : ℂ)⁻¹ * (∫ r in (0 : ℝ)..R, angular f z r)‖ ≤ _
  rw [norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  refine (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr Real.pi_pos.le)).trans_eq ?_
  field_simp

end NonlinearHodge.PaperGeometry.CauchyGreen
end
