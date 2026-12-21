import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith

/-!
# Oscillation near a zero of a local representative

Schwarz's lemma on the model space bounds a holomorphic function vanishing
at the center by one eighth of its uniform bound on the smaller ball.
-/

namespace NonlinearBKNMorphism.ProjectiveMonodromy

theorem oscillation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {r : ℝ} (hr : 0 < r) {f : E → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball x r))
    {M : ℝ} (hb : ∀ z ∈ Metric.ball x r, ‖f z‖ ≤ M) (h0 : f x = 0)
    {y : E} (hy : y ∈ Metric.ball x (r / 8)) : ‖f y‖ ≤ M / 3 := by
  have hM := (norm_nonneg _).trans (hb x (Metric.mem_ball_self hr))
  have hm : Set.MapsTo f (Metric.ball x r) (Metric.closedBall (f x) M) := by
    intro z hz
    simpa only [Metric.mem_closedBall,h0,dist_zero_right] using hb z hz
  have hd := Metric.mem_ball.mp hy
  calc
    ‖f y‖ = dist (f y) (f x) := by rw [h0,dist_zero_right]
    _ ≤ M / r * dist y x := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf hm
      (Metric.mem_ball.mpr (by linarith))
    _ ≤ M / r * (r / 8) := mul_le_mul_of_nonneg_left hd.le (div_nonneg hM hr.le)
    _ = M / 8 := by rw [← mul_div_assoc,div_mul_cancel₀ _ hr.ne']
    _ ≤ M / 3 := by linarith

end NonlinearBKNMorphism.ProjectiveMonodromy
