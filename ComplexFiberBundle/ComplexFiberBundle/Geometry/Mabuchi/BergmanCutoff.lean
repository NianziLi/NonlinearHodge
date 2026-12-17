import ComplexFiberBundle.Geometry.Mabuchi.BergmanWirtinger
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

/-- A nonnegative continuous density vanishes when its integral
against each squared cutoff is bounded by a fixed multiple of the
square of the supremum norm of the derivative of that cutoff. -/
theorem vanishing_of_cutoff_bound (e : Coord n → ℝ)
    (he : Continuous e) (hn : ∀ z, 0 ≤ e z) (A : ℝ)
    (hb : ∀ (η : Coord n → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      ∀ R : ℝ, 0 ≤ R → (∀ z w, ‖fderiv ℝ η z w‖ ≤ R * ‖w‖) →
        (∫ z, η z ^ 2 * e z) ≤ R ^ 2 * A) (x : Coord n) :
    e x = 0 := by
  let b : ContDiffBump (0 : Coord n) := ⟨1,2,by norm_num,by norm_num⟩
  let a : ContDiffBump x := ⟨1,2,by norm_num,by norm_num⟩
  have ha : Continuous (fun z => a z ^ 2 * e z) := (a.continuous.pow 2).mul he
  have hc : HasCompactSupport (fun z => a z ^ 2 * e z) :=
    (a.hasCompactSupport.comp_left (g := fun r : ℝ => r^2) (by simp)).mul_right (f' := e)
  have hs : ContDiff ℝ ∞ (b : Coord n → ℝ) := b.contDiff
  obtain ⟨B,hB⟩ := (hs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv ℝ)
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hu : (∫ z, a z ^ 2 * e z) ≤ 0 := by
    have ht : Tendsto (fun t : ℝ => (B * t) ^ 2 * A) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul B |>.pow 2 |>.mul_const A)
    apply ge_of_tendsto ht
    have ht' : Tendsto (fun t : ℝ => t * (2 + ‖x‖)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const (2 + ‖x‖)
    filter_upwards [self_mem_nhdsWithin, ht'.eventually (gt_mem_nhds zero_lt_one)] with t ht₀ ht₁
    change 0 < t at ht₀
    let η := fun z => b (t • z)
    have hη : ContDiff ℝ ∞ η := hs.comp ((t • ContinuousLinearMap.id ℝ (Coord n))).contDiff
    have hηc : HasCompactSupport η := b.hasCompactSupport.comp_smul ht₀.ne'
    have hηd (z w : Coord n) : ‖fderiv ℝ η z w‖ ≤ B * t * ‖w‖ := by
      have hd := ((hs.differentiable (by simp)) (t • z)).hasFDerivAt.comp z
        ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul t)
      change ‖fderiv ℝ (⇑b ∘ (fun u : Coord n => t • u)) z w‖ ≤ _
      rw [hd.fderiv]
      change ‖fderiv ℝ (⇑b) (t • z) (t • w)‖ ≤ _
      refine ((fderiv ℝ (⇑b) (t • z)).le_opNorm _).trans ?_
      rw [norm_smul,Real.norm_of_nonneg ht₀.le,mul_assoc B]
      exact mul_le_mul_of_nonneg_right (hB _) (by positivity)
    refine le_trans ?_ (hb η hη hηc (B*t) (by positivity) hηd)
    have hη' : HasCompactSupport (fun z => η z ^ 2 * e z) :=
      (hηc.comp_left (g := fun r : ℝ => r^2) (by simp)).mul_right (f' := e)
    apply integral_mono (ha.integrable_of_hasCompactSupport hc)
      (((hη.continuous.pow 2).mul he).integrable_of_hasCompactSupport hη')
    intro z
    apply mul_le_mul_of_nonneg_right _ (hn z)
    by_cases hz : a z = 0
    · simp [hz,sq_nonneg]
    have hz' : z ∈ Function.support a := hz
    rw [a.support_eq,Metric.mem_ball] at hz'
    have hz₀ : ‖z‖ ≤ 2 + ‖x‖ :=
      (norm_le_norm_sub_add z x).trans (add_le_add (by rw [← dist_eq_norm]; exact hz'.le) le_rfl)
    have h1 : η z = 1 := by
      apply b.one_of_mem_closedBall
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg ht₀.le]
      exact (mul_le_mul_of_nonneg_left hz₀ ht₀.le).trans ht₁.le
    change a z ^ 2 ≤ η z ^ 2
    rw [h1]
    exact pow_le_pow_left₀ a.nonneg a.le_one _
  by_contra hx
  have hx₁ : a x = 1 := a.eventuallyEq_one.self_of_nhds
  have hp : 0 < ∫ z, a z ^ 2 * e z :=
    ha.integral_pos_of_hasCompactSupport_nonneg_ne_zero hc
      (fun z => mul_nonneg (sq_nonneg _) (hn z)) (x := x) (by simp [hx₁,hx])
  exact hp.not_ge hu

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
