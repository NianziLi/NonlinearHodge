import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Mean values of holomorphic maps on complex affine lines -/

noncomputable section

open Complex MeasureTheory Metric Set
open scoped Real
set_option maxHeartbeats 800000

namespace NonlinearHodge.PaperGeometry.MultiComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Cauchy's formula at the center is the vector-valued circle average. -/
theorem unitCircle_mean (g : ℂ → F) (hg : DifferentiableOn ℂ g (closedBall 0 1)) :
    (∫ θ : ℝ in (0)..2 * π, g (Complex.exp ((θ : ℂ) * I))) =
      ((2 * π : ℝ) : ℂ) • g 0 := by
  have h := hg.circleIntegral_sub_inv_smul (w := 0) (mem_ball_self zero_lt_one)
  have hI : I⁻¹ * ((2:ℂ) * (π:ℂ) * I) = 2 * (π:ℂ) := by
    rw [mul_comm (2 * (π:ℂ)) I, ← mul_assoc, inv_mul_cancel₀ I_ne_zero, one_mul]
  simpa only [circleIntegral, deriv_circleMap, sub_zero, circleMap, ofReal_one, one_mul,
    zero_add, smul_smul, mul_right_comm (_ : ℂ) I, mul_inv_cancel₀ (exp_ne_zero _),
    intervalIntegral.integral_smul, inv_mul_cancel₀ I_ne_zero, one_smul, hI, one_mul, ofReal_mul, ofReal_ofNat] using
      congrArg (fun v : F => I⁻¹ • v) h

/-- Mean value identity when the whole complex affine disk lies in the
domain of differentiation. The domain need not itself be a ball. -/
theorem affineLine_mean {u : Set E} {f : E → F} (hf : DifferentiableOn ℂ f u)
    (x w : E) (hdisk : ∀ z : ℂ, ‖z‖ ≤ 1 → x + z • w ∈ u) :
    (∫ θ : ℝ in (0)..2 * π, f (x + Complex.exp ((θ : ℂ) * I) • w)) =
      ((2 * π : ℝ) : ℂ) • f x := by
  have hline : Differentiable ℂ (fun z : ℂ => x + z • w) :=
    (differentiable_const x).add (differentiable_id.smul_const w)
  have h := unitCircle_mean (fun z => f (x + z • w))
    (hf.comp hline.differentiableOn (fun z hz => hdisk z (by simpa [mem_closedBall] using hz)))
  simpa using h

end NonlinearHodge.PaperGeometry.MultiComplex
