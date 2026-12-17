import ComplexFiberBundle.Geometry.Mabuchi.LocalKernelDerivative

noncomputable section
open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution NNReal
open NzLean.HolomorphicConnections.FiberSmoothing
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalRoof

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : E → ℝ} {D K : Set E}

/-- Extend the potential from a neighbourhood of the compact set while
retaining its first derivative and almost-everywhere second derivatives there. -/
theorem compact_extension (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    (hd : DifferentiableOn ℝ U D) (hl : LocallyLipschitzOn D (fderiv ℝ U)) :
    ∃ f : E → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      ∀ x ∈ K, f =ᶠ[𝓝 x] U := by
  obtain ⟨r,hr,hsub⟩ := hK.exists_cthickening_subset_open hD hKD
  obtain ⟨χ,hχ,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    (isOpen_thickening (δ := r) (E := K)) (isClosed_cthickening (δ := r/2) (E := K))
    (cthickening_subset_thickening' hr (by linarith) K)
  have hc : tsupport χ ⊆ cthickening r K := by
    rw [tsupport,hs]
    exact closure_thickening_subset_cthickening _ _
  have hU : ContDiffOn ℝ 1 U D := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen hD]
    exact ⟨hd,by simp,contDiffOn_zero.mpr hl.continuousOn⟩
  refine ⟨χ * U,contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro y
    by_cases hy : y ∈ D
    · exact hχ.contDiffAt.mul (hU.contDiffAt (hD.mem_nhds hy))
    have ht : y ∉ tsupport χ := fun h => hy (hsub (hc h))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_tsupport χ |>.isOpen_compl |>.eventually_mem ht] with z hz
    simp [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport χ from hz)]
  · have : HasCompactSupport χ := hK.cthickening.of_isClosed_subset (isClosed_tsupport χ) hc
    exact this.mul_right
  · intro x hx
    filter_upwards [closedBall_mem_nhds x (half_pos hr)] with y hy
    rw [Pi.mul_apply,(he y).mp (closedBall_subset_cthickening hx _ hy),one_mul]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Uniform convergence of the smoothed functions on a compact set. -/
theorem kernel_uniform {f : E → ℝ} {ρ : ℕ → ℝ} {k : ℕ → E → ℝ} {B : ℝ}
    (hK : IsCompact K) (hf : Continuous f)
    (hk : ∀ n, Kernel μ (ρ n) B (k n)) (hρ : Tendsto ρ atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n => S μ (k n) f) f atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hc : IsCompact (cthickening 1 K) := hK.cthickening
  obtain ⟨δ,hδ,he⟩ := Metric.uniformContinuousOn_iff.mp
      (hc.uniformContinuousOn_of_continuous hf.continuousOn) (ε/2) (half_pos hε)
  filter_upwards [hρ.eventually (gt_mem_nhds hδ),hρ.eventually (gt_mem_nhds zero_lt_one)]
    with n hn hn' x hx
  rw [dist_comm]
  refine lt_of_le_of_lt (dist_convolution_le (half_pos hε).le (hk n).support
    (hk n).nonneg (hk n).mass hf.aestronglyMeasurable ?_) (half_lt_self hε)
  intro y hy
  exact (he _ (closedBall_subset_cthickening hx _ (mem_closedBall.mpr
    ((mem_ball.mp hy).trans hn').le)) _ (self_subset_cthickening K hx) ((mem_ball.mp hy).trans hn)).le

end ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
