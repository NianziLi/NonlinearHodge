import Mathlib

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff NNReal
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalRoof

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {K r : ℝ}

/-- A local quadratic bound for centered differences in all directions. -/
def QuadraticBound (f : E → ℝ) (x : E) (K r : ℝ) : Prop :=
  ∀ y, ‖y - x‖ < r → ∀ h, ‖h‖ < r → |f (y+h) + f (y-h) - 2*f y| ≤ K*‖h‖^2

namespace QuadraticBound

def step (n : ℕ) : ℝ := (2 ^ n : ℝ)⁻¹

def slopeSeq (f : E → ℝ) (x v : E) (n : ℕ) : ℝ :=
  2^n * (f (x + step n • v) - f x)

theorem step_zero : Tendsto step atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))

theorem step_norm (v : E) (n : ℕ) : ‖step n • v‖ ≤ ‖v‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by unfold step; positivity : 0 < step n)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))

variable (h : QuadraticBound f x K r) (hr : 0 < r)
include h

theorem slope_bound (v : E) (n : ℕ) (hv : ‖step (n+1) • v‖ < r) :
    dist (slopeSeq f x v n) (slopeSeq f x v (n+1)) ≤ (K*‖v‖^2/2)/2/2^n := by
  let a := step (n+1) • v
  have ha : a + a = step n • v := by
    unfold a
    rw [← add_smul,step,step,pow_succ,mul_inv]
    congr 1
    ring
  have H := h (x+a) (by rwa [add_sub_cancel_left]) a hv
  rw [add_assoc,ha,add_sub_cancel_right] at H
  have eq : slopeSeq f x v n - slopeSeq f x v (n+1) =
      2^n * (f (x + step n • v) + f x - 2*f (x+a)) := by
    unfold slopeSeq a
    rw [pow_succ]
    ring
  rw [Real.dist_eq,eq,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^n)]
  refine (mul_le_mul_of_nonneg_left H (by positivity : (0:ℝ) ≤ 2^n)).trans_eq ?_
  unfold a step
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),pow_succ]
  field_simp
  ring

include hr in
theorem slope_limit (v : E) : ∃ a : ℝ, Tendsto (slopeSeq f x v) atTop (𝓝 a) := by
  have hv : Tendsto (fun n => step (n+1) • v) atTop (𝓝 (0:E)) := by
    simpa only [Function.comp_def,zero_smul] using
      (step_zero.comp (tendsto_add_atTop_nat 1)).smul (tendsto_const_nhds (x := v))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hv.norm.eventually (gt_mem_nhds (by rwa [norm_zero] : ‖(0:E)‖ < r)))
  apply cauchySeq_tendsto_of_complete
  refine (cauchySeq_shift N).mp (cauchySeq_of_le_geometric_two (C := K*‖v‖^2/2/2^N) ?_)
  intro n
  have he := h.slope_bound v (n+N) (hN _ (Nat.le_add_left _ _))
  rw [pow_add] at he
  rw [Nat.add_right_comm n 1 N]
  refine he.trans_eq ?_
  ring

theorem slope_error {v : E} {a : ℝ} (hv : ‖v‖ < r)
    (hlim : Tendsto (slopeSeq f x v) atTop (𝓝 a)) :
    |f (x+v) - f x - a| ≤ K*‖v‖^2/2 := by
  have hm := dist_le_of_le_geometric_two_of_tendsto₀ (C := K*‖v‖^2/2)
    (fun n => h.slope_bound v n ((step_norm v _).trans_lt hv)) hlim
  simpa only [slopeSeq,step,Real.dist_eq,pow_zero,inv_one,one_smul,one_mul] using hm

include hr in
theorem slope_additive (a : E → ℝ) (ha : ∀ v, Tendsto (slopeSeq f x v) atTop (𝓝 (a v)))
    (v w : E) : a (v+w) + a (v-w) - 2*a v = 0 := by
  let F := fun n => slopeSeq f x (v+w) n + slopeSeq f x (v-w) n - 2*slopeSeq f x v n
  have hF : Tendsto F atTop (𝓝 (a (v+w) + a (v-w) - 2*a v)) :=
    ((ha _).add (ha _)).sub ((ha v).const_mul 2)
  have ht (z : E) : ∀ᶠ n in atTop, ‖step n • z‖ < r := by
    have h0 : Tendsto (fun n => step n • z) atTop (𝓝 (0:E)) := by
      simpa only [zero_smul] using step_zero.smul (tendsto_const_nhds (x := z))
    exact h0.norm.eventually (gt_mem_nhds (by rwa [norm_zero] : ‖(0:E)‖ < r))
  have he : ∀ᶠ n in atTop, |F n| ≤ step n * (K * ‖w‖^2) := by
    filter_upwards [ht v,ht w] with n hv hw
    have h₀ := h (x+step n • v) (by rwa [add_sub_cancel_left]) (step n • w) hw
    have eq : F n = 2^n * (f (x+step n • v+step n • w) +
        f (x+step n • v-step n • w) - 2 * f (x+step n • v)) := by
      simp only [F,slopeSeq,smul_add,smul_sub,← add_assoc,← add_sub_assoc]
      ring
    rw [eq,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^n)]
    refine (mul_le_mul_of_nonneg_left h₀ (by positivity : (0:ℝ) ≤ 2^n)).trans_eq ?_
    unfold step
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    field_simp
  have hle := le_of_tendsto_of_tendsto hF.abs (step_zero.mul_const _) he
  rw [zero_mul] at hle
  exact abs_nonpos_iff.mp hle

end QuadraticBound
end ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
end
