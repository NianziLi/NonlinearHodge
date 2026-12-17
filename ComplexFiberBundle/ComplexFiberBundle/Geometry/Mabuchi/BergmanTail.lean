import ComplexFiberBundle.Geometry.Mabuchi.BergmanRadial

noncomputable section
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

private theorem quadratic_growth {N t c C p : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t)
    (hb : p ≤ C * (N*t+t^2)) :
    N^2*c+p ≤ N^2 * (|c| + |C| * (t+t^2)) := by
  have hN' : 0 < N := by linarith
  have ha : N*t + t^2 ≤ N^2 * (t+t^2) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith) ht)
      (le_mul_of_one_le_left (sq_nonneg _) (by nlinarith))
  calc
    _ ≤ N^2 * |c| + |C| * (N*t+t^2) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _))
        (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
    _ ≤ N^2 * |c| + |C| * (N^2 * (t+t^2)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (abs_nonneg C))
    _ = _ := by ring

private theorem quartic_dominates {N B D b : ℝ} (hN : 1 ≤ N) (hb : 0 ≤ b)
    (h : B + b ≤ N^2*D) : N^2*B - N^4*D ≤ -b := by
  have e := mul_le_mul_of_nonneg_left h (sq_nonneg N)
  have e' : b ≤ N^2*b := le_mul_of_one_le_left hb (by nlinarith)
  linarith

/-- Outside the fixed enlarged ball the quartic lower barrier absorbs the
quadratic and linear growth, uniformly in the spatial variable. -/
theorem exterior_gaussian_bound {N c C R t s p q : ℝ}
    (hR : 1 ≤ R) (ht : R+2 ≤ t) (hs : t^2 ≤ s) (hN : 1 ≤ N)
    (hn : (|c| + 2*|C| + 1) * (R^2+1) ≤ N^2)
    (hb : p ≤ C*(N*t+t^2)) (hl : N^4*(s-R^2) ≤ q) :
    N^2*c+p-q ≤ -s := by
  have h₀ : 0 ≤ t := by linarith
  have h₁ : 1 ≤ s := by nlinarith
  have h₂ : 1 ≤ s-R^2 := by nlinarith
  refine (sub_le_sub (quadratic_growth hN h₀ hb) hl).trans
    (quartic_dominates hN (by linarith) ?_)
  have h₃ : t+t^2 ≤ 2*s := by nlinarith
  have h₄ : s ≤ (R^2+1)*(s-R^2) := by
    nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg R)]
  calc
    _ ≤ |c| * s + |C| * (2*s) + s :=
      add_le_add (add_le_add (le_mul_of_one_le_right (abs_nonneg c) h₁)
        (mul_le_mul_of_nonneg_left h₃ (abs_nonneg C))) le_rfl
    _ = (|c| + 2*|C| + 1) * s := by ring
    _ ≤ (|c| + 2*|C| + 1) * ((R^2+1)*(s-R^2)) :=
      mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hn (by linarith)

private theorem nat_square_atTop : Tendsto (fun N : ℕ => (N : ℝ)^2) atTop atTop := by
  have h : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine tendsto_atTop.mpr ?_
  intro a
  filter_upwards [h.eventually (eventually_ge_atTop a),h.eventually (eventually_ge_atTop 1)]
    with N h₁ h₂
  change a ≤ (N : ℝ) at h₁
  change (1 : ℝ) ≤ N at h₂
  change a ≤ (N : ℝ)^2
  nlinarith

/-- At every point strictly outside the limiting disk the exponent tends
to minus infinity, even in the fixed-width annulus. -/
theorem exterior_exponent_limit {c C R : ℝ} {w : Coord n} {P : ℕ → Coord n → ℂ}
    {χ : ℕ → Coord n → ℝ} (hw : R^2 < radiusSq w)
    (hl : ∀ᶠ N : ℕ in atTop, ∀ y, (N : ℝ)^4 * (radiusSq y - R^2) ≤ χ N y)
    (hb : ∀ᶠ N : ℕ in atTop, ∀ y, ‖P N y‖ ≤ C*((N:ℝ)*‖y‖+‖y‖^2)) :
    Tendsto (fun N : ℕ => (N:ℝ)^2*c+(P N w).re-χ N w) atTop atBot := by
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun N : ℕ => (N : ℝ)^2 * (radiusSq w - R^2)) atTop atTop :=
    nat_square_atTop.atTop_mul_const (sub_pos.mpr hw)
  refine tendsto_atBot.mpr ?_
  intro a
  filter_upwards [hN.eventually (eventually_ge_atTop 1),hl,hb,
    hs.eventually (eventually_ge_atTop (|c| + |C| * (‖w‖+‖w‖^2) + |a|))] with N hn h₁ h₂ h₃
  have h := quadratic_growth (c := c) hn (norm_nonneg w)
    ((Complex.re_le_norm (P N w)).trans (h₂ w))
  exact (sub_le_sub h (h₁ w)).trans
    ((quartic_dominates hn (abs_nonneg a) h₃).trans (neg_abs_le a))

/-- The fixed cutoff weight is integrable even before taking the limit. -/
theorem integrable_exp_neg_cutoff {N : ℕ} {R : ℝ} {χ : Coord n → ℝ} (hN : 1 ≤ N)
    (hχ : Continuous χ) (hl : ∀ w, (N : ℝ)^4 * (radiusSq w - R^2) ≤ χ w) :
    Integrable (fun w => Real.exp (-χ w)) volume := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hb := (integrable_exp_neg_radiusSq n).const_mul (Real.exp ((N : ℝ)^4 * R^2))
  refine hb.mono' hχ.neg.rexp.aestronglyMeasurable (Eventually.of_forall ?_)
  intro w
  simp only [Real.norm_eq_abs,Real.abs_exp,← Real.exp_add,Real.exp_le_exp]
  have hh : radiusSq w ≤ (N:ℝ)^4 * radiusSq w :=
    le_mul_of_one_le_left (radiusSq_nonneg w) (one_le_pow₀ hN')
  linarith [hl w]

/-- Local boundedness and the exterior quartic cutoff give a common
integrable Gaussian majorant. The only exceptional set for the pointwise
limit is the Euclidean sphere. -/
theorem tail_integral_limit {R c C M : ℝ} {P : ℕ → Coord n → ℂ} {χ : ℕ → Coord n → ℝ}
    {H : Coord n → ℝ} (hR : 1 ≤ R) (hP : ∀ N, Continuous (P N))
    (hχ : ∀ᶠ N : ℕ in atTop, Continuous (χ N))
    (hl : ∀ᶠ N : ℕ in atTop, ∀ w, (N : ℝ)^4 * (radiusSq w - R^2) ≤ χ N w)
    (hb : ∀ᶠ N : ℕ in atTop, ∀ w, ‖P N w‖ ≤ C*((N:ℝ)*‖w‖+‖w‖^2))
    (hm : ∀ᶠ N : ℕ in atTop, ∀ w ∈ closedBall (0 : Coord n) (R+2),
      (N:ℝ)^2*c+(P N w).re-χ N w ≤ M)
    (hp : ∀ w ∈ disk n R, Tendsto (fun N : ℕ => (N:ℝ)^2*c+(P N w).re-χ N w)
      atTop (𝓝 (-H w))) :
    (∀ᶠ N : ℕ in atTop, Integrable (fun w => Real.exp ((N:ℝ)^2*c+(P N w).re-χ N w)) volume) ∧
    Tendsto (fun N : ℕ => ∫ w, Real.exp ((N:ℝ)^2*c+(P N w).re-χ N w)) atTop
      (𝓝 (∫ w in disk n R, Real.exp (-H w))) := by
  let F (N : ℕ) (w : Coord n) := Real.exp ((N:ℝ)^2*c+(P N w).re-χ N w)
  let L := max 0 (M + (n : ℝ)*(R+2)^2)
  let B (w : Coord n) := Real.exp L * Real.exp (-radiusSq w)
  have hB : Integrable B volume :=
    (integrable_exp_neg_radiusSq n).const_mul (Real.exp L)
  have hmeas : ∀ᶠ N : ℕ in atTop, AEStronglyMeasurable (F N) volume := by
    filter_upwards [hχ] with N hc
    have h : Continuous (F N) := by
      unfold F
      exact ((continuous_const.add (Complex.continuous_re.comp (hP N))).sub hc).rexp
    exact h.aestronglyMeasurable
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ N : ℕ in atTop, ∀ᵐ w ∂volume, ‖F N w‖ ≤ B w := by
    filter_upwards [hN.eventually (eventually_ge_atTop 1),hl,hb,hm,
      nat_square_atTop.eventually (eventually_ge_atTop ((|c| + 2*|C| + 1) * (R^2+1)))]
      with N hn h₁ h₂ h₃ h₄
    refine Eventually.of_forall fun w => ?_
    simp only [F,B,Real.norm_eq_abs,Real.abs_exp,← Real.exp_add,Real.exp_le_exp]
    by_cases hw : ‖w‖ ≤ R+2
    · have e : radiusSq w ≤ (n:ℝ)*(R+2)^2 :=
        (radiusSq_le_norm_sq w).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hw 2) (by positivity))
      have h₅ : M + (n:ℝ)*(R+2)^2 ≤ L := le_max_right _ _
      linarith [h₃ w (by simpa [mem_closedBall] using hw)]
    · have h₅ : 0 ≤ L := le_max_left _ _
      exact (exterior_gaussian_bound hR (le_of_not_ge hw) (norm_sq_le_radiusSq w) hn h₄
        ((Complex.re_le_norm (P N w)).trans (h₂ w)) (h₁ w)).trans (by linarith)
  refine ⟨?_,?_⟩
  · filter_upwards [hmeas,hbound] with N h₁ h₂
    exact hB.mono' h₁ h₂
  · rw [← integral_indicator (isOpen_disk n R).measurableSet]
    refine tendsto_integral_filter_of_dominated_convergence B hmeas hbound hB ?_
    have hnull : ∀ᵐ w : Coord n ∂volume, radiusSq w ≠ R^2 := by
      rw [ae_iff]
      simpa using (volume_radiusSq_eq_zero n (r := R) (by linarith))
    filter_upwards [hnull] with w hw
    rcases lt_or_gt_of_ne hw with hlt | hgt
    · rw [Set.indicator_of_mem (show w ∈ disk n R from hlt)]
      exact (hp w hlt).rexp
    · rw [Set.indicator_of_notMem (show w ∉ disk n R from not_lt.mpr hgt.le)]
      exact Real.tendsto_exp_atBot.comp (exterior_exponent_limit (c := c) hgt hl hb)

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
