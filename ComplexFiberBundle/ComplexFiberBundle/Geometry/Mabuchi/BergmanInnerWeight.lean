import ComplexFiberBundle.Geometry.Mabuchi.BergmanWeightBounds
import ComplexFiberBundle.Geometry.Mabuchi.BergmanTaylorPhase
import ComplexFiberBundle.Geometry.Mabuchi.BergmanCircleLevi

noncomputable section
open Set Filter Metric Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open Complex (I)

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {R M c ρ : ℝ}
    {P : ℕ → Coord n → ℂ} {F : ℕ → Coord n → ℝ} {H : Coord n → ℝ}

/-- Restriction of the real Hessian to a complex line gives a rotation
invariant trace, with no positivity assumption on the Hessian. -/
theorem curv_phase_invariant (f : Coord n → ℝ) (x : Coord n)
    (α : ℂ) (ha : ‖α‖ = 1) (z : Coord n) :
    curv f x (α • z) (I • (α • z)) / 2 = curv f x z (I • z) / 2 := by
  let B := fderiv ℝ (fderiv ℝ f) x
  let T : ℂ →L[ℝ] Coord n :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight z).restrictScalars ℝ
  have ht := plane_quarter_trace (B.bilinearComp T T) α
  change B (α • z) (α • z) + B ((I*α) • z) ((I*α) • z) =
    (B ((1:ℂ) • z) ((1:ℂ) • z) + B (I • z) (I • z)) * ‖α‖^2 at ht
  rw [ha,one_pow,mul_one,one_smul,mul_smul] at ht
  have hs (v : Coord n) : I • (I • v) = -v := by
    rw [smul_smul,Complex.I_mul_I,neg_one_smul]
  rw [curv_apply,curv_apply,hs,hs,map_neg,map_neg]
  unfold B at ht
  linarith only [ht]

private theorem inner_disk_bound (hρ : 0 < ρ) (hρR : ρ < R) :
    disk n ρ ⊆ closedBall (0 : Coord n) (R+2) := by
  intro w hw
  have h : |‖w‖| ≤ |ρ| :=
    sq_le_sq.mp ((norm_sq_le_radiusSq w).trans (show radiusSq w < ρ^2 from hw).le)
  rw [abs_of_pos hρ] at h
  rw [mem_closedBall,dist_zero_right]
  exact (le_abs_self _).trans (h.trans (by linarith))

/-- A fixed smaller radius gives a uniform gap to the quartic wall.
For large N the cutoff therefore leaves the inner weight unchanged. -/
theorem cutoff_inner_eventually (hρ : 0 < ρ) (hρR : ρ < R)
    (hF : ∀ᶠ N : ℕ in atTop, ∀ w ∈ closedBall (0 : Coord n) (R+2), |F N w| ≤ M) :
    ∀ᶠ N : ℕ in atTop, ∀ w ∈ disk n ρ,
      cutoff R N (F N) w = (N:ℝ)^2 * F N w := by
  have hgap : 0 < R^2 - ρ^2 := by nlinarith
  filter_upwards [cutoff_threshold ((M+1)/(R^2-ρ^2)),hF] with N hn hf w hw
  have hb := inner_disk_bound hρ hρR hw
  have hlow := (abs_le.mp (hf w hb)).1
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hn.1
  have h₂ : (1:ℝ) ≤ (N:ℝ)^2 := by nlinarith
  have h₃ : M+1 ≤ (N:ℝ)^2 * (R^2-ρ^2) :=
    (div_le_iff₀ hgap).mp ((le_add_of_nonneg_right zero_le_one).trans hn.2)
  have h₄ : (N:ℝ)^2 * (radiusSq w-R^2) + 1 ≤ F N w := by
    have he := mul_le_mul_of_nonneg_left (show radiusSq w < ρ^2 from hw).le (sq_nonneg (N:ℝ))
    linarith only [hlow,h₃,he]
  apply cutoff_eq_fst hb
  linarith only [mul_le_mul_of_nonneg_left h₄ (sq_nonneg (N:ℝ)),h₂]

/-- After subtracting the holomorphic Taylor phase, the rescaled weights
are bounded above on the enlarged ball and converge on each inner disk. -/
theorem inner_weight_limit
    (hF : ∀ᶠ N : ℕ in atTop, ∀ w ∈ closedBall (0 : Coord n) (R+2), |F N w| ≤ M)
    (hH : Continuous H)
    (ht : TendstoUniformlyOn (fun (N : ℕ) w => (N:ℝ)^2 * (F N w - c) - (P N w).re)
      H atTop (closedBall 0 (R+2))) :
    (∃ L : ℝ, ∀ᶠ N : ℕ in atTop, ∀ w ∈ closedBall (0 : Coord n) (R+2),
      (N:ℝ)^2*c + (P N w).re - cutoff R N (F N) w ≤ L) ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < R → TendstoUniformlyOn
      (fun (N : ℕ) w => (N:ℝ)^2*c + (P N w).re - cutoff R N (F N) w)
      (fun w => -H w) atTop (disk n ρ) := by
  constructor
  · obtain ⟨b,hb⟩ := (isCompact_closedBall (0 : Coord n) (R+2)).bddAbove_image
      hH.neg.continuousOn
    refine ⟨b+1,?_⟩
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp ht) 1 zero_lt_one] with N hn w hw
    have h := hn w hw
    rw [Real.dist_eq,abs_lt] at h
    have h₁ : -H w ≤ b := hb (mem_image_of_mem _ hw)
    linarith only [h.2,h₁,cutoff_ge_fst N (F N) hw]
  · intro ρ hρ hρR
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp ht) ε hε,
      cutoff_inner_eventually hρ hρR hF] with N hn he w hw
    have h := hn w (inner_disk_bound hρ hρR hw)
    rw [Real.dist_eq,abs_lt] at h
    rw [he w hw,Real.dist_eq,abs_lt]
    constructor <;> linarith only [h.1,h.2]

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
