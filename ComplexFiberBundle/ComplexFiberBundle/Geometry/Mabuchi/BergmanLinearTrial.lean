import ComplexFiberBundle.Geometry.Mabuchi.BergmanTaylorPhase
import ComplexFiberBundle.Geometry.Mabuchi.BergmanWeightBounds
import ComplexFiberBundle.Geometry.Mabuchi.BergmanInside
import ComplexFiberBundle.Geometry.Mabuchi.BergmanTail

noncomputable section
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff NNReal
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000

variable {n N : ℕ} {T : Set ℝ} {r R C M : ℝ} {z w : Coord n}
  {φ : ℝ × Coord n → ℝ} {p : ℝ × Coord n}

theorem half_disk_bounds (hw : w ∈ disk n (1 / 2)) :
    ‖w‖^2 ≤ 1 ∧ ‖w‖ ≤ 1 := by
  change radiusSq w < (1 / 2 : ℝ)^2 at hw
  have h := norm_sq_le_radiusSq w
  constructor <;> nlinarith

/-- On the fixed half-unit disk the regularized maximum equals the first
weight, with a scale threshold independent of the outer radius R ≥ 1. -/
theorem cutoff_half_disk {F : Coord n → ℝ} (hR : 1 ≤ R) (hN : 1 ≤ N)
    (hM : 2 * M + 1 + 1 ≤ (N:ℝ)^2)
    (hw : w ∈ disk n (1 / 2)) (hF : |F w| ≤ M) :
    cutoff R N F w = (N:ℝ)^2 * F w := by
  have hin : w ∈ closedBall 0 (R+2) := by
    rw [mem_closedBall,dist_zero_right]
    linarith only [(half_disk_bounds hw).2,hR]
  apply cutoff_eq_fst hin
  change radiusSq w < (1 / 2 : ℝ)^2 at hw
  have hs : 1/2 ≤ R^2 - radiusSq w := by nlinarith
  have hm : M+1 ≤ (N:ℝ)^2 * (R^2 - radiusSq w) := by
    linarith only [hM,mul_le_mul_of_nonneg_left hs (sq_nonneg (N:ℝ))]
  have hp : (1:ℝ) ≤ (N:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hN)
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg (N:ℝ)),hp,
    mul_le_mul_of_nonneg_left (abs_le.mp hF).1 (sq_nonneg (N:ℝ))]

/-- An upper bound needs only one admissible function, which the quartic
cutoff makes available, and a local upper approximation by a holomorphic
linear function on a fixed disk. -/
theorem linear_trial_upper (hR : 1 ≤ R) (hN : 1 ≤ N)
    (hM : 2 * M + 1 + 1 ≤ (N:ℝ)^2) (hc : Continuous (familyWeight R N φ p))
    (hb : ∀ w ∈ disk n (1 / 2), |φ (p.1,p.2 + (N:ℝ)⁻¹ • w)| ≤ M)
    (he : ∀ w ∈ disk n (1 / 2),
      (N:ℝ)^2 * (φ (p.1,p.2 + (N:ℝ)⁻¹ • w) - φ p) -
        (linearPhase (fun y => φ (p.1,y)) p.2 N w).re ≤ C) :
    logKernel (familyWeight R N φ p) - (N:ℝ)^2 * φ p ≤ upper_constant n C := by
  have hI := integrable_exp_neg_cutoff (R := R) hN hc
    (cutoff_ge R N (fun w => φ (p.1,p.2 + (N:ℝ)⁻¹ • w)))
  have hu : ∃ f, HolUnit (familyWeight R N φ p) f := by
    let : IsFiniteMeasure (wVol (familyWeight R N φ p)) :=
      isFiniteMeasure_withDensity_ofReal hI.2
    exact ⟨fun _ => 1,differentiable_const _,memLp_const _,rfl⟩
  refine inside_upper hc (linearPhase (fun y => φ (p.1,y)) p.2 N).differentiable
    (map_zero _) hu ?_
  intro w hw
  rw [familyWeight,cutoff_half_disk hR hN hM hw (hb w hw)]
  linarith only [he w hw]

/-- Convert the unscaled first-order Taylor inequality to a bound for the
real part of the normalized holomorphic linear phase. -/
theorem linearPhase_of_taylor {v : Coord n → ℝ} {x : Coord n} (hN : 1 ≤ N)
    (hw : w ∈ disk n (1 / 2))
    (ht : |v (x+(N:ℝ)⁻¹ • w) - v x -
      fderiv ℝ v x ((x+(N:ℝ)⁻¹ • w)-x)| ≤ C * ‖(x+(N:ℝ)⁻¹ • w)-x‖^2) :
    (N:ℝ)^2 * (v (x+(N:ℝ)⁻¹ • w) - v x) - (linearPhase v x N w).re ≤ |C| := by
  rw [add_sub_cancel_left] at ht
  have hp : N ≠ 0 := Nat.ne_of_gt hN
  have he : (N:ℝ)^2 * fderiv ℝ v x ((N:ℝ)⁻¹ • w) = (linearPhase v x N w).re := by
    have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hp
    rw [linearPhase_re,map_smul,smul_eq_mul]
    field_simp
  rw [← he,← mul_sub]
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht) (sq_nonneg (N:ℝ))).trans
  rw [mul_left_comm,scale_norm_square hp]
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)).trans
    (mul_le_of_le_one_right (abs_nonneg C) (half_disk_bounds hw).1)

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
