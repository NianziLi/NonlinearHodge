import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.Schwarz

/-!
# Oscillation of holomorphic maps on expanding strips

Phragmén–Lindelöf carries the common boundary estimate to each strip.
The vector-valued Schwarz lemma then controls oscillation inside the
inscribed disk without a choice of basis on the target.
-/

noncomputable section
open Set Filter Metric Asymptotics
open scoped Topology

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private lemma strip_estimate {f : ℂ → V} {t C : ℝ} (ht : 0 < t)
    (hf : Differentiable ℂ f) (hb : ∀ z : ℂ, |z.im| = t → ‖f z‖ ≤ C)
    (hs : ∃ B : ℝ, ∀ z : ℂ, |z.im| ≤ t → ‖f z‖ ≤ B)
    (z : ℂ) (hz : |z.im| ≤ t) : ‖f z‖ ≤ C := by
  obtain ⟨B,hB⟩ := hs
  obtain ⟨ha,hc⟩ := abs_le.mp hz
  refine PhragmenLindelof.horizontal_strip hf.diffContOnCl ?_ ?_ ?_ ha hc
  · refine ⟨0,div_pos Real.pi_pos (by linarith),0,isBigO_iff.mpr ⟨B,?_⟩⟩
    rw [eventually_inf_principal]
    refine Eventually.of_forall fun w hw => ?_
    simpa only [zero_mul,Real.exp_zero,norm_one,mul_one] using
      hB w (abs_le.mpr ⟨hw.1.le,hw.2.le⟩)
  · exact fun w hw => hb w (by rw [hw,abs_neg,abs_of_pos ht])
  · exact fun w hw => hb w (by rw [hw,abs_of_pos ht])

/-- For entire maps bounded separately on each strip with a common
boundary bound, subtracting the value at zero gives pointwise decay. -/
theorem tendsto_strip_difference (f : ℕ → ℂ → V) (t : ℕ → ℝ)
    (ht : Tendsto t atTop atTop) (h : ∀ n, Differentiable ℂ (f n))
    (hb : ∃ C : ℝ, ∀ n (z : ℂ), |z.im| = t n → ‖f n z‖ ≤ C)
    (hs : ∀ n, ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ t n → ‖f n z‖ ≤ C)
    (z : ℂ) : Tendsto (fun n => f n z - f n 0) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hb
  have lim : Tendsto (fun n => (C + C) / t n * ‖z‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ((tendsto_const_nhds (x := C + C)).div_atTop ht).mul_const ‖z‖
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [ht.eventually (eventually_gt_atTop ‖z‖)] with n hn
  have hn' : 0 < t n := lt_of_le_of_lt (norm_nonneg z) hn
  have hb' := strip_estimate hn' (h n) (hC n) (hs n)
  have hmap : MapsTo (f n) (ball (0 : ℂ) (t n)) (closedBall (f n 0) (C + C)) := by
    intro w hw
    have hw' : ‖w‖ < t n := by simpa only [mem_ball,dist_zero_right] using hw
    exact (mem_closedBall.mpr ((dist_le_norm_add_norm _ _).trans (add_le_add
      (hb' w ((Complex.abs_im_le_norm w).trans hw'.le))
      (hb' 0 (by simpa only [Complex.zero_im,abs_zero] using hn'.le)))))
  have hz : z ∈ ball (0 : ℂ) (t n) := by simpa only [mem_ball,dist_zero_right] using hn
  simpa only [← dist_eq_norm_sub,dist_zero_right] using
    Complex.dist_le_div_mul_dist_of_mapsTo_ball (h n).differentiableOn hmap hz

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

end
