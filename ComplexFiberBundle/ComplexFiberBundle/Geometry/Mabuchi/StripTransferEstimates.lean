import Mathlib

noncomputable section
open Set Metric
open scoped Topology ContDiff Manifold
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E Y : Type*} [NormedAddCommGroup E]
    {a : ℝ → Y → ℝ} {c d : E → Y} {z w x : E} {M L r C ε : ℝ}

private theorem patch_shift_inside (hw : w ∈ ball x r) {k : E} (hk : ‖k‖ ≤ r) :
    w+k ∈ ball x (2*r) ∧ w-k ∈ ball x (2*r) := by
  rw [mem_ball,dist_eq_norm] at hw
  constructor
  · rw [mem_ball,dist_eq_norm,add_sub_right_comm]
    linarith only [norm_add_le (w-x) k,hw,hk]
  · rw [mem_ball,dist_eq_norm,sub_right_comm]
    linarith only [norm_sub_le (w-x) k,hw,hk]

variable (hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ y, |a t y| ≤ M)
    (hl : ∀ y ∈ ball x (2*r), ∀ y' ∈ ball x (2*r), ‖y-y'‖ ≤ r →
      ∀ t ∈ Icc (0:ℝ) 1, |a t (d y) - a t (d y')| ≤ L * ‖y-y'‖)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hC : 0 < C) (hε : 0 < ε)
    (hfit : C * ε ≤ r/2) (hw : w ∈ ball x r) (he : c z = d w)
    (hmove : ∀ h : E, ‖h‖ ≤ ε → ∃ k k' : E,
      d (w+k) = c (z+h) ∧ d (w+k') = c (z-h) ∧ ‖k‖ ≤ C * ‖h‖ ∧
      ‖k'‖ ≤ C * ‖h‖ ∧ ‖k+k'‖ ≤ C * ‖h‖ ^ 2)

include hb hl hM hL hC hε hfit hw he hmove in
theorem patch_transfer_spatial (h : E) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    |a t (c z) - a t (c (z+h))| ≤ max (L*C) (2*M/ε) * ‖h‖ := by
  by_cases hs : ‖h‖ ≤ ε
  · obtain ⟨k,_,hk,_,hu,_,_⟩ := hmove h hs
    have hr := (dist_nonneg.trans_lt (mem_ball.mp hw))
    have hk' : ‖k‖ ≤ r := hu.trans
      ((mul_le_mul_of_nonneg_left hs hC.le).trans (hfit.trans (half_le_self hr.le)))
    have hd : ‖w - (w+k)‖ = ‖k‖ := by rw [← sub_sub,sub_self,zero_sub,norm_neg]
    have hh := hl w (ball_subset_ball (by linarith) hw) (w+k) (patch_shift_inside hw hk').1
      (hd.trans_le hk') t ht
    rw [he,← hk]
    rw [hd] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left hu hL).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · have h₁ := (abs_sub _ _).trans (add_le_add (hb t ht (c z)) (hb t ht (c (z+h))))
    have h₂ := mul_le_mul_of_nonneg_left (le_of_not_ge hs) (show 0 ≤ 2*M/ε by positivity)
    rw [div_mul_cancel₀ _ hε.ne'] at h₂
    rw [← two_mul] at h₁
    exact h₁.trans (h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

include hb hl hM hL hC hε hfit hw he hmove in
/-- The error in replacing the second transported increment by the negative
of the first one is controlled by spatial Lipschitz regularity. -/
theorem patch_transfer_upper {U : ℝ} (hU : 0 ≤ U)
    (hu : ∀ y ∈ ball x (2*r), ∀ k : E, ‖k‖ ≤ r → ∀ t τ : ℝ,
      y+k ∈ ball x (2*r) → y-k ∈ ball x (2*r) →
      t+τ ∈ Icc (0:ℝ) 1 → t-τ ∈ Icc (0:ℝ) 1 →
      a (t+τ) (d (y+k)) + a (t-τ) (d (y-k)) - 2*a t (d y) ≤ U * (τ^2 + ‖k‖^2))
    (h : E) (t τ : ℝ) (hp : t+τ ∈ Icc (0:ℝ) 1) (hm : t-τ ∈ Icc (0:ℝ) 1) :
    a (t+τ) (c (z+h)) + a (t-τ) (c (z-h)) - 2*a t (c z) ≤
      max (U*(1+C ^ 2)+L*C) (4*M/ε^2) * (τ^2 + ‖h‖^2) := by
  by_cases hs : ‖h‖ ≤ ε
  · obtain ⟨k,k',hk,hk',hu₁,hu₂,hkk⟩ := hmove h hs
    have hr := dist_nonneg.trans_lt (mem_ball.mp hw)
    have hch := (mul_le_mul_of_nonneg_left hs hC.le).trans hfit
    have hk₁ := hu₁.trans (hch.trans (half_le_self hr.le))
    have hk₂ := hu₂.trans (hch.trans (half_le_self hr.le))
    obtain ⟨hwp,hwm⟩ := patch_shift_inside hw hk₁
    have hd : ‖(w+k') - (w-k)‖ = ‖k+k'‖ := by congr 1; abel
    have hd' : ‖(w+k') - (w-k)‖ ≤ r := by
      rw [hd]
      linarith only [norm_add_le k k',hu₁,hu₂,hch]
    have hl' := hl _ (patch_shift_inside hw hk₂).1 _ hwm hd' _ hm
    rw [hd] at hl'
    have hh := (le_abs_self _).trans
      (hl'.trans (mul_le_mul_of_nonneg_left hkk hL))
    have hu' := hu _ (ball_subset_ball (by linarith) hw) _ hk₁ t τ hwp hwm hp hm
    rw [← hk,← hk',he]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu₁ 2) hU
    have h1 := mul_nonneg (mul_nonneg hL hC.le) (sq_nonneg τ)
    have h2 := mul_nonneg (mul_nonneg hU (sq_nonneg C)) (sq_nonneg τ)
    have h3 := mul_nonneg hU (sq_nonneg ‖h‖)
    linarith only [hh,hu',hq,h1,h2,h3]
  · have ht : t ∈ Icc (0:ℝ) 1 := by
      constructor <;> linarith only [hp.1,hp.2,hm.1,hm.2]
    have hu₁ := (le_abs_self _).trans (hb _ hp (c (z+h)))
    have hu₂ := (le_abs_self _).trans (hb _ hm (c (z-h)))
    have hu₃ := (abs_le.mp (hb _ ht (c z))).1
    have hd : ε ^ 2 ≤ τ ^ 2 + ‖h‖^2 :=
      (pow_le_pow_left₀ hε.le (le_of_not_ge hs) 2).trans (le_add_of_nonneg_left (sq_nonneg _))
    have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ 4*M/ε^2 by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at hh
    exact (show a (t+τ) (c (z+h)) + a (t-τ) (c (z-h)) - 2*a t (c z) ≤ 4*M by
      linarith only [hu₁,hu₂,hu₃]).trans
      (hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
