import ComplexFiberBundle.Geometry.Mabuchi.KernelLevi
import ComplexFiberBundle.Geometry.Mabuchi.MollificationScales

noncomputable section
open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution NNReal
open NzLean.HolomorphicConnections.FiberSmoothing
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalRoof

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E]
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} {D K : Set E} {f U : E → ℝ}

private theorem scale_bound {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {t : ℝ} (ht : |t| ≤ 1) {y : H} {R : ℝ} (hy : ‖y‖ ≤ R) : ‖t • y‖ ≤ R := by
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hy

/-- A strict smooth approximation on a compact subset of an open chart.
The Hessians are uniformly bounded there and converge pointwise everywhere
the gradient is differentiable. -/
theorem strict_mollification (μ : Measure E) [μ.IsAddHaarMeasure]
    (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    (hd : DifferentiableOn ℝ U D) (hl : LocallyLipschitzOn D (fderiv ℝ U))
    (hA : ContinuousOn A D) (hpos : ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ K, ∀ a : E, c * ‖a‖ ^ 2 ≤ 2 * A x a (Complex.I • a))
    (hae : ∀ᵐ x ∂μ, x ∈ D → DifferentiableAt ℝ (fderiv ℝ U) x ∧
      ∀ a : E, 0 ≤ 2 * A x a (Complex.I • a) + fderiv ℝ (fderiv ℝ U) x a a +
        fderiv ℝ (fderiv ℝ U) x (Complex.I • a) (Complex.I • a)) :
    ∃ u : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (u n)) ∧ TendstoUniformlyOn u U atTop K ∧
      (∃ C : ℝ, ∀ n, ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ (u n)) x‖ ≤ C) ∧
      (∀ x ∈ K, DifferentiableAt ℝ (fderiv ℝ U) x →
        Tendsto (fun n => fderiv ℝ (fderiv ℝ (u n)) x) atTop (𝓝 (fderiv ℝ (fderiv ℝ U) x))) ∧
      ∀ n, ∀ x ∈ K, Strict A (u n) x := by
  obtain ⟨c,hc,hcx⟩ := hpos
  obtain ⟨r,hr,hsub⟩ := hK.exists_cthickening_subset_open hD hKD
  have hKr : IsCompact (cthickening r K) := hK.cthickening
  obtain ⟨f,hf,hcf,he⟩ := compact_extension hD hKr hsub hd hl
  obtain ⟨L,hL⟩ := (hl.mono hsub).exists_lipschitzOnWith_of_compact hKr
  obtain ⟨B,ρ,k,hB,hk,hρ,hr',hvar⟩ := kernel_scales μ hK hr hc (hA.mono hsub)
  let F := fun n => S μ (k n) f
  let t := fun n : ℕ => (1 + 1 / ((n : ℝ)+1))⁻¹
  have hF (n : ℕ) : ContDiff ℝ ∞ (F n) := (hk n).smooth_S hf.continuous
  have ht : Tendsto t atTop (𝓝 1) := by
    simpa only [add_zero,inv_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        tendsto_one_div_add_atTop_nhds_zero_nat).inv₀ (by simp)
  have htt (n : ℕ) : |t n| ≤ 1 := by
    have h : 0 < t n := by dsimp [t]; positivity
    rw [abs_of_pos h]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hdF (n : ℕ) : fderiv ℝ (F n) = S μ (k n) (fderiv ℝ f) :=
    kernel_first (hk n) hf hcf
  have hfe (y : E) (hy : y ∈ cthickening r K) :
      fderiv ℝ f =ᶠ[𝓝 y] fderiv ℝ U := (he y hy).fderiv
  have hfl (x : E) (hx : x ∈ K) :
      LipschitzOnWith L (fderiv ℝ f) (closedBall x r) := by
    intro y hy z hz
    have hy' := closedBall_subset_cthickening hx r hy
    have hz' := closedBall_subset_cthickening hx r hz
    rw [(hfe y hy').eq_of_nhds,(hfe z hz').eq_of_nhds]
    exact hL hy' hz'
  have hfc := hf.continuous_fderiv one_ne_zero
  refine ⟨fun n => t n • F n, fun n => (hF n).const_smul (t n), ?_, ?_, ?_, ?_⟩
  · have hu := scale_uniform hK hf.continuous.continuousOn ht htt
      (kernel_uniform hK hf.continuous hk hρ)
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn x hx
    rw [← (he x (self_subset_cthickening K hx)).eq_of_nhds]
    exact hn x hx
  · refine ⟨B * L, fun n x hx => ?_⟩
    rw [hess_scale (hF n),hdF]
    refine scale_bound (H := E →L[ℝ] E →L[ℝ] ℝ) (htt n) ?_
    exact kernel_hessian_bound (hk n) (hr' n) hfc (hfl x hx)
  · intro x hx hxx
    have hfx := hfe x (self_subset_cthickening K hx)
    have hlim := kernel_gradient_limit hB hk hρ hfc (hxx.congr_of_eventuallyEq hfx)
    simp_rw [fun n => hess_scale (hF n) (t n) x,hdF]
    simpa only [one_smul,hfx.fderiv_eq (𝕜 := ℝ)] using ht.smul hlim
  · intro n x hx a ha
    have hh : ∀ᵐ y ∂μ, y ∈ closedBall x r →
        DifferentiableAt ℝ (fderiv ℝ f) y ∧ ∀ v : E,
          0 ≤ 2 * A y v (Complex.I • v) + fderiv ℝ (fderiv ℝ f) y v v +
            fderiv ℝ (fderiv ℝ f) y (Complex.I • v) (Complex.I • v) := by
      filter_upwards [hae] with y hy hy'
      have hmem := closedBall_subset_cthickening hx r hy'
      obtain ⟨h₁,h₂⟩ := hy (hsub hmem)
      rw [(hfe y hmem).fderiv_eq (𝕜 := ℝ)]
      exact ⟨h₁.congr_of_eventuallyEq (hfe y hmem),h₂⟩
    have hv := kernel_levi (hk n) (hr' n) _ hfc (hfl x hx) hh (hvar n x hx) a
    rw [hess_scale (hF n),hdF]
    simp only [smul_apply,smul_eq_mul]
    let d := 1 / ((n : ℝ)+1)
    change -2 * (A x a (Complex.I • a) + d * c / 4 * ‖a‖ ^ 2) ≤ _ at hv
    have hp : 0 < d := by dsimp [d]; positivity
    have hne : 0 < 1 + d := by positivity
    have h1 := mul_le_mul_of_nonneg_left (hcx x hx a) hp.le
    have h2 : 0 < d * c * ‖a‖ ^ 2 :=
      mul_pos (mul_pos hp hc) (sq_pos_of_pos (norm_pos_iff.mpr ha))
    have hs : 0 < (1+d) * (2 * A x a (Complex.I • a)) +
        (fderiv ℝ (S μ (k n) (fderiv ℝ f)) x a a +
         fderiv ℝ (S μ (k n) (fderiv ℝ f)) x (Complex.I • a) (Complex.I • a)) := by
      linarith only [hv,h1,h2]
    have h3 := mul_pos (inv_pos.mpr hne) hs
    rw [mul_add,inv_mul_cancel_left₀ hne.ne',mul_add,← add_assoc] at h3
    exact h3

end ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
