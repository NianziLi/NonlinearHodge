import ComplexFiberBundle.Geometry.Mabuchi.MollificationCutoff
import ComplexFiberBundle.Geometry.Mabuchi.KernelGradientLimit

noncomputable section
open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution NNReal
open NzLean.HolomorphicConnections.FiberSmoothing
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalRoof

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} {D K : Set E} {f U : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℂ E] [NormedSpace ℂ E] in
theorem scale_uniform {F : ℕ → E → ℝ} {t : ℕ → ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (ht : Tendsto t atTop (𝓝 1))
    (htt : ∀ n, |t n| ≤ 1) (hF : TendstoUniformlyOn F f atTop K) :
    TendstoUniformlyOn (fun n => t n • F n) f atTop K := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hf
  have ha : Tendsto (fun n => |1 - t n| * M) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).abs.mul_const M
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [ha.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendstoUniformlyOn_iff.mp hF (ε/2) (half_pos hε)] with n hn hu x hx
  have h₁ : dist (f x) (t n * f x) < ε/2 := by
    rw [Real.dist_eq,← one_sub_mul,abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg _)) hn
  have h₂ : dist (t n * f x) (t n * F n x) < ε/2 := by
    rw [Real.dist_eq,← mul_sub,abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (htt n)) (hu x hx)
  exact (dist_triangle _ (t n * f x) _).trans_lt
    ((add_lt_add h₁ h₂).trans_eq (add_halves ε))

theorem kernel_scales (μ : Measure E) [μ.IsAddHaarMeasure] (hK : IsCompact K)
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hA : ContinuousOn A (cthickening r K)) :
    ∃ (B : ℝ) (ρ : ℕ → ℝ) (k : ℕ → E → ℝ), 0 ≤ B ∧
      (∀ n, Kernel μ (ρ n) B (k n)) ∧ Tendsto ρ atTop (𝓝 0) ∧ (∀ n, ρ n < r) ∧
      ∀ n : ℕ, ∀ x ∈ K, ∀ y ∈ closedBall x (ρ n),
        dist (A y) (A x) ≤ 1 / ((n : ℝ)+1) * c / 4 := by
  have hu : UniformContinuousOn A (cthickening r K) := by
    refine (hK.cthickening (r := r)).uniformContinuousOn_of_continuous (f := A) ?_
    exact hA
  obtain ⟨B,hB,hk⟩ := kernel_scale_family μ
  have step (n : ℕ) : ∃ (h : ℝ) (κ : E → ℝ), Kernel μ h B κ ∧ h < r ∧
      h ≤ 1 / ((n : ℝ)+1) ∧ ∀ x ∈ K, ∀ y ∈ closedBall x h,
        dist (A y) (A x) ≤ 1 / ((n : ℝ)+1) * c / 4 := by
    obtain ⟨δ,hδ,he⟩ := (Metric.uniformContinuousOn_iff (f := A)).mp hu
      (1 / ((n : ℝ)+1) * c / 4) (by positivity)
    let h := min (min (δ/2) (r/2)) (1 / ((n : ℝ)+1))
    have hh : 0 < h := by dsimp [h]; positivity
    have hr' : h < r := (min_le_of_left_le (min_le_right _ _)).trans_lt (half_lt_self hr)
    have hδ' : h < δ := (min_le_of_left_le (min_le_left _ _)).trans_lt (half_lt_self hδ)
    obtain ⟨κ,hκ⟩ := hk h hh
    refine ⟨h,κ,hκ,hr',min_le_right _ _,fun x hx y hy => ?_⟩
    exact (he _ (closedBall_subset_cthickening hx _ (closedBall_subset_closedBall hr'.le hy))
      _ (self_subset_cthickening K hx) ((mem_closedBall.mp hy).trans_lt hδ')).le
  choose ρ k h using step
  refine ⟨B,ρ,k,hB,fun n => (h n).1,?_,fun n => (h n).2.1,fun n => (h n).2.2.2⟩
  exact squeeze_zero (fun n => (h n).1.pos.le) (fun n => (h n).2.2.1)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem kernel_hessian_bound {κ : E → ℝ} {x : E} {h R r : ℝ} {L : ℝ≥0}
    (hk : Kernel μ h R κ) (hr : h < r)
    (hg : Continuous (fderiv ℝ f))
    (hl : LipschitzOnWith L (fderiv ℝ f) (closedBall x r)) :
    ‖fderiv ℝ (S μ κ (fderiv ℝ f)) x‖ ≤ R * L := by
  have hp := hk.pos.trans hr
  have he := kernel_gradient_error (x := x) hk hg 0 L.coe_nonneg (by
    intro y hy
    have h' := hl.dist_le_mul _ (closedBall_subset_closedBall hr.le hy)
      _ (mem_closedBall_self hp.le)
    simpa only [dist_eq_norm,zero_apply,sub_zero] using h')
  simpa using he

end ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
