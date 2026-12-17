import ComplexFiberBundle.Topology.Surfaces.PuncturedDiskTurns

noncomputable section
open Set Metric Filter
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


theorem increment_diameter (x : ℂ) {r : ℝ} (hr : 0 < r) :
    increment (fun t => nearEnd x r t - farEnd x r t) = Real.pi := by
  let g := fun t : I => Complex.log (2 * (r:ℂ)) + (↑(Real.pi * t.val) : ℂ) * Complex.I
  have hc : Continuous g := by unfold g; fun_prop
  have hh (t : I) : Complex.exp (g t) = nearEnd x r t - farEnd x r t := by
    have hn : 2 * (r:ℂ) ≠ 0 := by exact_mod_cast (mul_pos (by norm_num : (0:ℝ)<2) hr).ne'
    unfold g
    rw [Complex.exp_add,Complex.exp_log hn]
    unfold nearEnd farEnd halfVector
    ring
  rw [increment_eq hc hh]
  simp [g]

def centered (H : ℂ → ℂ) (p z : ℂ) := H (p + z/2) - H (p - z/2)

lemma half_pair {u v p : ℂ} {R : ℝ} (hu : u ∈ closedBall p (R/2))
    (hv : v ∈ closedBall p (R/2)) :
    ‖u-v‖ ≤ R := by
  rw [← dist_eq_norm]
  exact (dist_triangle_right u v p).trans
    ((add_le_add (mem_closedBall.mp hu) (mem_closedBall.mp hv)).trans_eq (add_halves _))

lemma center_ball {p z : ℂ} {R : ℝ} (hz : z ∈ closedBall (0:ℂ) R) :
    p + z/2 ∈ closedBall p (R/2) ∧ p - z/2 ∈ closedBall p (R/2) := by
  simp only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_right_comm p _ p,
    sub_self,zero_sub,norm_neg,norm_div,Complex.norm_ofNat]
  have h := mem_closedBall_zero_iff.mp hz
  constructor <;> linarith

lemma center_odd (H : ℂ → ℂ) (p z : ℂ) : centered H p (-z) = -centered H p z := by
  simp [centered,neg_div,sub_eq_add_neg]

lemma center_cont {H : ℂ → ℂ} {R : ℝ} {p : ℂ} (hc : ContinuousOn H (closedBall p (R/2))) :
    ContinuousOn (centered H p) (closedBall 0 R) :=
  (hc.comp (show ContinuousOn (fun z : ℂ => p+z/2) _ from by fun_prop)
    (fun _ hz => (center_ball hz).1)).sub
    (hc.comp (show ContinuousOn (fun z : ℂ => p-z/2) _ from by fun_prop)
      (fun _ hz => (center_ball hz).2))

lemma center_ne {H : ℂ → ℂ} {R : ℝ} {p : ℂ} (hi : InjOn H (closedBall p (R/2))) :
    ∀ z ∈ closedBall (0:ℂ) R, z ≠ 0 → centered H p z ≠ 0 := by
  intro z hz hn
  apply sub_ne_zero.mpr
  intro he
  have ht := hi (center_ball hz).1 (center_ball hz).2 he
  apply hn
  linear_combination ht

def slidePoint (p u v : ℂ) (s : I) : ℂ := (1-s.val) • u + s.val • (p + (u-v)/2)

lemma slidePoint_mem {p u v : ℂ} {R : ℝ} (hu : u ∈ closedBall p (R/2))
    (hv : v ∈ closedBall p (R/2)) (s : I) : slidePoint p u v s ∈ closedBall p (R/2) :=
  convex_closedBall p (R/2) hu
    (center_ball (mem_closedBall_zero_iff.mpr (half_pair hu hv))).1
    (sub_nonneg.mpr s.property.2) s.property.1 (sub_add_cancel _ _)

lemma slidePoint_ne {u v : ℂ} (p : ℂ) (huv : u ≠ v) (s : I) :
    slidePoint p u v s ≠ slidePoint p v u s := by
  intro h
  apply huv
  simp only [slidePoint,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one] at h
  linear_combination h

lemma slidePoint_cont {p : ℂ} {u v : I → ℂ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun q : I × I => slidePoint p (u q.2) (v q.2) q.1) := by
  unfold slidePoint
  fun_prop

theorem secant_pair_unit {p x : ℂ} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    {u v : I → ℂ} (hu : Continuous u) (hv : Continuous v)
    (hu' : ∀ t, u t ∈ closedBall p (R/2)) (hv' : ∀ t, v t ∈ closedBall p (R/2))
    (h₁ : u 1 = v 0) (h₂ : v 1 = u 0)
    {H : ℂ → ℂ} (hc : ContinuousOn H (closedBall p (R/2)))
    (hi : InjOn H (closedBall p (R/2))) (h₃ : ∀ t, H (u t) = nearEnd x r t)
    (h₄ : ∀ t, H (v t) = farEnd x r t) :
    increment (fun t => u t - v t) = Real.pi ∨
      increment (fun t => u t - v t) = -Real.pi := by
  have hn (t : I) : u t ≠ v t := fun e =>
    near_far x hr t ((h₃ t).symm.trans ((congrArg H e).trans (h₄ t)))
  have hop : Opposes (fun t => u t - v t) := ⟨hu.sub hv,fun t => sub_ne_zero.mpr (hn t),
    by rw [h₁,h₂,neg_sub]⟩
  refine hop.unit hR (fun t => half_pair (hu' t) (hv' t)) (center_cont hc)
    (center_ne hi) (center_odd H p) ?_
  let W := fun s t : I => H (slidePoint p (u t) (v t) s) - H (slidePoint p (v t) (u t) s)
  have hw : Continuous (Function.uncurry W) :=
    (hc.comp_continuous (slidePoint_cont hu hv) (fun q => slidePoint_mem (hu' _) (hv' _) _)).sub
      (hc.comp_continuous (slidePoint_cont hv hu) (fun q => slidePoint_mem (hv' _) (hu' _) _))
  have hw' (s t : I) : W s t ≠ 0 := sub_ne_zero.mpr (fun e =>
    slidePoint_ne p (hn t) s (hi (slidePoint_mem (hu' t) (hv' t) s)
      (slidePoint_mem (hv' t) (hu' t) s) e))
  have hw'' (s : I) : W s 1 = -W s 0 := by simp only [W,h₁,h₂,neg_sub]
  have he : increment (W 1) = increment (W 0) := logSecants.family W hw hw' hw'' 1 0
  have hleft : W 1 = centered H p ∘ (fun t => u t - v t) := by
    funext t
    simp only [W,slidePoint,show (1:I).val = (1:ℝ) from rfl,sub_self,zero_smul,zero_add,one_smul,
      Function.comp_apply,centered,show p+(v t-u t)/2 = p-(u t-v t)/2 by ring]
  have hright : W 0 = fun t => nearEnd x r t - farEnd x r t := by
    funext t
    simp [W,slidePoint,h₃,h₄]
  rw [hleft,hright,increment_diameter x hr] at he
  exact he

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
