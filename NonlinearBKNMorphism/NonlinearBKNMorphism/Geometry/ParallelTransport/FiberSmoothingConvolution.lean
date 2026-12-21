import NonlinearBKNMorphism.Geometry.ParallelTransport.FiberSmoothingKernel

/-! # One step of smoothing and its error -/

noncomputable section
open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution

namespace NzLean.HolomorphicConnections.FiberSmoothing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h D M : ℝ} {κ : E → ℝ} {f : E → F} {x : E}

def S (μ : Measure E) (κ : E → ℝ) (f : E → F) : E → F :=
  κ ⋆[lsmul ℝ ℝ, μ] f

theorem Kernel.smooth_S (hk : Kernel μ h D κ) (hf : Continuous f) :
    ContDiff ℝ ∞ (S μ κ f) :=
  hk.compact.contDiff_convolution_left _ hk.smooth hf.locallyIntegrable

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem Kernel.compact_S (hk : Kernel μ h D κ) (hf : HasCompactSupport f) :
    HasCompactSupport (S μ κ f) :=
  hk.compact.convolution _ hf

theorem Kernel.fderiv_S (hk : Kernel μ h D κ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    fderiv ℝ (S μ κ f) = S μ κ (fderiv ℝ f) := by
  funext x
  unfold S
  rw [(hc.hasFDerivAt_convolution_right _ hk.smooth.continuous.locallyIntegrable
    (hf.of_le (by simp)) x).fderiv]
  have eq : (lsmul ℝ ℝ (E := F)).precompR E = lsmul ℝ ℝ := by
    ext a b
    rfl
  rw [eq]

theorem Kernel.norm_fderiv_S (hk : Kernel μ h D κ) (hf : Continuous f)
    (hM : 0 ≤ M) (hb : ∀ y ∈ closedBall x h, ‖f y‖ ≤ M) :
    ‖fderiv ℝ (S μ κ f) x‖ ≤ D/h * M := by
  let L := (lsmul ℝ ℝ (E := F)).precompL E
  have hi := ((hk.smooth.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
    (μ := μ) (hk.compact.fderiv ℝ)).norm.mul_const M
  have he (t : E) : ‖L (fderiv ℝ κ t) (f (x-t))‖ ≤ ‖fderiv ℝ κ t‖ * M := by
    by_cases h₀ : fderiv ℝ κ t = 0
    · simp only [h₀,map_zero,zero_apply,norm_zero,zero_mul,le_refl]
    have hs : t ∈ closedBall (0:E) h :=
      (closure_minimal (hk.support.trans ball_subset_closedBall) isClosed_closedBall)
        (support_fderiv_subset ℝ h₀)
    have hw : x - t ∈ closedBall x h := by
      rw [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
      rwa [mem_closedBall,dist_zero_right] at hs
    refine (L _ _).opNorm_le_bound (by positivity) ?_
    intro v
    change ‖(fderiv ℝ κ t v) • f (x-t)‖ ≤ _
    rw [norm_smul,mul_right_comm]
    exact mul_le_mul ((fderiv ℝ κ t).le_opNorm v) (hb _ hw) (norm_nonneg _) (by positivity)
  have bd := norm_integral_le_of_norm_le hi (Eventually.of_forall he)
  rw [integral_mul_const] at bd
  unfold S
  rw [(hk.compact.hasFDerivAt_convolution_left _ (hk.smooth.of_le (by simp))
    hf.locallyIntegrable x).fderiv,convolution_def]
  exact bd.trans (mul_le_mul_of_nonneg_right hk.cost hM)

variable [CompleteSpace F]

theorem Kernel.norm_S (hk : Kernel μ h D κ) (hf : Continuous f)
    (hM : 0 ≤ M) (hb : ∀ y ∈ closedBall x h, ‖f y‖ ≤ M) :
    ‖S μ κ f x‖ ≤ M := by
  rw [← dist_zero_right]
  exact dist_convolution_le hM hk.support hk.nonneg hk.mass hf.aestronglyMeasurable
    (fun y hy => by rw [dist_zero_right]; exact hb y (ball_subset_closedBall hy))

theorem Kernel.first_error (hk : Kernel μ h D κ) (hf : ContDiff ℝ ∞ f)
    (hM : 0 ≤ M) (hb : ∀ y ∈ closedBall x h, ‖fderiv ℝ f y‖ ≤ M) :
    ‖f x - S μ κ f x‖ ≤ h * M := by
  rw [norm_sub_rev, ← dist_eq_norm]
  refine dist_convolution_le (mul_nonneg hk.pos.le hM) hk.support hk.nonneg hk.mass
    hf.continuous.aestronglyMeasurable ?_
  intro y hy
  have he := (convex_closedBall x h).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by simp) z) hb (mem_closedBall_self hk.pos.le)
    (ball_subset_closedBall hy)
  rw [dist_eq_norm,mul_comm h]
  rw [mem_ball,dist_eq_norm] at hy
  exact he.trans (mul_le_mul_of_nonneg_left hy.le hM)

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem Kernel.S_comp (hk : Kernel μ h D κ) (hf : Continuous f) (L : F →L[ℝ] G) :
    S μ κ (L ∘ f) = L ∘ S μ κ f := by
  funext x
  have hi := (hk.compact.convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
    hk.smooth.continuous.locallyIntegrable hf x).integrable (μ := μ)
  unfold S
  rw [Function.comp_apply,convolution_def,convolution_def,← L.integral_comp_comm hi]
  simp only [Function.comp_apply,lsmul_apply,map_smul]

omit [CompleteSpace F] in
theorem Kernel.S_add (hk : Kernel μ h D κ) {g : E → F}
    (hf : Continuous f) (hg : Continuous g) :
    S μ κ (f + g) = S μ κ f + S μ κ g := by
  exact (hk.compact.convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
    hk.smooth.continuous.locallyIntegrable hf).distrib_add
    (hk.compact.convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
      hk.smooth.continuous.locallyIntegrable hg)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [CompleteSpace F] in
theorem Kernel.S_congr (hk : Kernel μ h D κ) {g : E → F} (he : EqOn f g (closedBall x h)) :
    S μ κ f x = S μ κ g x := by
  unfold S
  rw [convolution_def,convolution_def]
  apply integral_congr_ae
  filter_upwards with t
  by_cases hc : κ t = 0
  · rw [hc,map_zero,zero_apply,zero_apply]
  have ht := hk.support (show t ∈ Function.support κ from hc)
  have hx : x-t ∈ closedBall x h := by
    rw [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    rw [mem_ball,dist_zero_right] at ht
    exact ht.le
  rw [he hx]


end NzLean.HolomorphicConnections.FiberSmoothing
