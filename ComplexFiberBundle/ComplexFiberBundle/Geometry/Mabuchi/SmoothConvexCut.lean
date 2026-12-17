import Mathlib

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

private def cutSlope (t : ℝ) : ℝ := Real.smoothTransition ((t + 2) / 4)

private theorem cutSlope_smooth : ContDiff ℝ ∞ cutSlope := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact h.comp ((contDiff_id.add contDiff_const).div_const 4)

private theorem cutSlope_left (t : ℝ) (ht : t ≤ -2) : cutSlope t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem cutSlope_right (t : ℝ) (ht : 2 ≤ t) : cutSlope t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem cutSlope_reflect (t : ℝ) : cutSlope t + cutSlope (-t) = 1 := by
  let x := (t + 2) / 4
  have h : (-t + 2) / 4 = 1 - x := by unfold x; ring
  unfold cutSlope
  rw [h]
  change Real.smoothTransition x + Real.smoothTransition (1 - x) = 1
  rw [Real.smoothTransition,Real.smoothTransition,sub_sub_cancel,
    add_comm (expNegInvGlue (1 - x)),← add_div]
  exact div_self (Real.smoothTransition.pos_denom x).ne'

private theorem cutSlope_integral : (∫ t in (-2:ℝ)..2, cutSlope t) = 2 := by
  have hc := cutSlope_smooth.continuous
  have hi : (∫ t in (-2:ℝ)..2, cutSlope t) + (∫ t in (-2:ℝ)..2, cutSlope (-t)) =
      ∫ _t in (-2:ℝ)..2, (1 : ℝ) := by
    have hc' : Continuous (fun t : ℝ => cutSlope (-t)) := hc.comp continuous_neg
    rw [← intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr (fun t _ => cutSlope_reflect t)
  rw [intervalIntegral.integral_comp_neg,neg_neg,intervalIntegral.integral_const,
    smul_eq_mul] at hi
  linarith

/-- A smooth convex truncation agreeing exactly with the positive part
outside the interval (-2,2). Reflection normalizes the additive constant. -/
theorem smoothConvexCut : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ t, t ≤ -2 → χ t = 0) ∧ (∀ t, 2 ≤ t → χ t = t) ∧
    (∀ t, 0 ≤ deriv χ t ∧ deriv χ t ≤ 1) ∧ (∀ t, 0 ≤ deriv (deriv χ) t) ∧
    (∀ t, t ≤ -2 → deriv χ t = 0) ∧ (∀ t, 2 ≤ t → deriv χ t = 1) := by
  let χ := fun x : ℝ => ∫ t in (-2:ℝ)..x, cutSlope t
  have hc := cutSlope_smooth.continuous
  have hd (t : ℝ) : HasDerivAt χ (cutSlope t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : deriv χ = cutSlope := funext fun t => (hd t).deriv
  have hs : ContDiff ℝ ∞ χ :=
    contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,he.symm ▸ cutSlope_smooth⟩
  have hm : Monotone cutSlope := by
    intro x y hxy
    apply Real.smoothTransition.monotone
    linarith
  refine ⟨χ,hs,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    have h : (∫ z in (-2:ℝ)..t, cutSlope z) = ∫ _z in (-2:ℝ)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_ge ht] at hz
      exact cutSlope_left _ hz.2
    exact h.trans (by simp)
  · intro t ht
    have h : (∫ z in (2:ℝ)..t, cutSlope z) = ∫ _z in (2:ℝ)..t, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le ht] at hz
      exact cutSlope_right _ hz.1
    unfold χ
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-2) 2) (hc.intervalIntegrable 2 t),
      cutSlope_integral,h,intervalIntegral.integral_const,smul_eq_mul]
    ring
  · rw [he]
    exact fun _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  · rw [he]
    exact fun _ => hm.deriv_nonneg
  · rw [he]
    exact cutSlope_left
  · rw [he]
    exact cutSlope_right

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
