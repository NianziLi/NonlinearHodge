import ComplexFiberBundle.Geometry.Mabuchi.BergmanLinearTrial
import ComplexFiberBundle.Geometry.Mabuchi.BergmanWeightDomain

noncomputable section
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff NNReal
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000

variable {n N : ℕ} {T : Set ℝ} {r R C M : ℝ} {z w : Coord n}
  {φ : ℝ × Coord n → ℝ} {p : ℝ × Coord n}

/-- The bound is independent of the outer cutoff radius and of the
space-time center. For each fixed cutoff radius the scale threshold is
uniform on the entire smaller closed cylinder. -/
theorem uniform_upper (hT : IsCompact T) (hr : 0 < r)
    (hc : ContinuousOn φ (T ×ˢ closedBall z (2*r)))
    (ht : ∃ C : ℝ, ∀ t ∈ T, ∀ x ∈ closedBall z (2*r),
      DifferentiableAt ℝ (fun w => φ (t,w)) x ∧
      ∀ y ∈ closedBall z (2*r),
        |φ (t,y) - φ (t,x) - fderiv ℝ (fun w => φ (t,w)) x (y-x)| ≤ C * ‖y-x‖^2) :
    ∃ M : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ᶠ N : ℕ in atTop, ∀ p ∈ T ×ˢ closedBall z r,
      logKernel (familyWeight R N φ p) - (N:ℝ)^2 * φ p ≤ M := by
  obtain ⟨C,hC⟩ := ht
  obtain ⟨B,hB⟩ := (hT.prod (isCompact_closedBall z (2*r))).exists_bound_of_continuousOn hc
  have hb : ∀ p ∈ T ×ˢ closedBall z (2*r), |φ p| ≤ B :=
    fun p hp => (Real.norm_eq_abs _).symm.trans_le (hB p hp)
  refine ⟨upper_constant n |C|,fun R hR => ?_⟩
  filter_upwards [familyWeight_continuous_on T hr hR hc hb,cutoff_threshold (2*B+1),
    shifted_domain T z hr R] with N hcont hN hdom p hp
  have hs (w : Coord n) (hw : w ∈ disk n (1 / 2)) :
      (p.1,p.2 + (N:ℝ)⁻¹ • w) ∈ T ×ˢ closedBall z (2*r) := by
    apply (hdom p hp).1 w
    rw [mem_closedBall,dist_zero_right]
    linarith only [(half_disk_bounds hw).2,hR]
  apply linear_trial_upper hR hN.1 hN.2 (hcont p hp) (fun w hw => hb _ (hs w hw))
  intro w hw
  have hx : p.2 ∈ closedBall z (2*r) := closedBall_subset_closedBall (by linarith) hp.2
  exact linearPhase_of_taylor (v := fun y => φ (p.1,y)) (x := p.2) hN.1 hw
    ((hC p.1 hp.1 p.2 hx).2 _ (hs w hw).2)

/-- A uniform Lipschitz bound on the spatial derivatives suffices for
the first-order Taylor estimate used in the kernel upper bound. -/
theorem uniform_upper_of_lipschitz (hT : IsCompact T) (hr : 0 < r)
    (hc : ContinuousOn φ (T ×ˢ closedBall z (2*r)))
    (hl : ∃ K : ℝ≥0, ∀ t ∈ T,
      (∀ x ∈ closedBall z (2*r), DifferentiableAt ℝ (fun w => φ (t,w)) x) ∧
      LipschitzOnWith K (fderiv ℝ (fun w => φ (t,w))) (closedBall z (2*r))) :
    ∃ M : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ᶠ N : ℕ in atTop, ∀ p ∈ T ×ˢ closedBall z r,
      logKernel (familyWeight R N φ p) - (N:ℝ)^2 * φ p ≤ M := by
  obtain ⟨K,hK⟩ := hl
  apply uniform_upper hT hr hc
  refine ⟨K,fun t ht x hx => ⟨(hK t ht).1 x hx,fun y hy => ?_⟩⟩
  let D := segment ℝ x y
  have hd : D ⊆ closedBall z (2*r) := (convex_closedBall z (2*r)).segment_subset hx hy
  have hb : D ⊆ closedBall x ‖y-x‖ :=
    (convex_closedBall x ‖y-x‖).segment_subset (mem_closedBall_self (norm_nonneg _))
      (by simp [mem_closedBall,dist_eq_norm])
  let v := fun w => φ (t,w)
  have ha (u : Coord n) (hu : u ∈ D) :
      ‖fderiv ℝ v u - fderiv ℝ v x‖ ≤ (K:ℝ) * ‖y-x‖ := by
    rw [← dist_eq_norm]
    exact ((hK t ht).2.dist_le_mul u (hd hu) x hx).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp (hb hu)) K.coe_nonneg)
  have hseg : Convex ℝ D := convex_segment x y
  have he := hseg.norm_image_sub_le_of_norm_fderiv_le'
    (f := v) (fun u hu => (hK t ht).1 u (hd hu)) ha
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [Real.norm_eq_abs,mul_assoc,← sq] at he
  exact he

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
