import ComplexFiberBundle.Geometry.Mabuchi.LocalKernelDerivative

noncomputable section
open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution NNReal
open NzLean.HolomorphicConnections.FiberSmoothing
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalRoof

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {x : E} {κ : E → ℝ} {h D : ℝ} {g : E → F}

omit [FiniteDimensional ℝ F] in
theorem kernel_first (hk : Kernel μ h D κ) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) : fderiv ℝ (S μ κ g) = S μ κ (fderiv ℝ g) := by
  funext y
  unfold S
  rw [(hc.hasFDerivAt_convolution_right _ hk.smooth.continuous.locallyIntegrable hg y).fderiv]
  have eq : (lsmul ℝ ℝ (E := F)).precompR E = lsmul ℝ ℝ := by
    ext a b
    rfl
  rw [eq]

theorem kernel_affine (hk : Kernel μ h D κ) (x : E) (a : F) (L : E →L[ℝ] F) :
    fderiv ℝ (S μ κ (fun y => a + L (y-x))) x = L := by
  let f := fun y => a + L (y-x)
  have hf (y : E) : HasFDerivAt f L y :=
    (L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)).const_add a
  have hl : LipschitzWith ‖L‖₊ f := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    dsimp [f]
    rw [dist_add_left]
    have e := L.lipschitzWith.dist_le_mul (u-x) (v-x)
    rw [dist_sub_right] at e
    exact e
  rw [(kernel_derivative (x := x) hk hl.continuous (lt_add_one h)
    hl.lipschitzOnWith (.of_forall fun y _ => (hf y).differentiableAt)).2]
  simp_rw [fun y => (hf y).fderiv]
  rw [integral_smul_const,hk.mass,one_smul]

/-- A bound on the error after subtracting the affine Taylor polynomial.
Only the first derivative of the smoothing kernel enters this estimate. -/
theorem kernel_gradient_error (hk : Kernel μ h D κ) (hg : Continuous g) (L : E →L[ℝ] F)
    {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ y ∈ closedBall x h, ‖g y - g x - L (y-x)‖ ≤ c * ‖y-x‖) :
    ‖fderiv ℝ (S μ κ g) x - L‖ ≤ D * c := by
  let a := fun y => g x + L (y-x)
  let r := g - a
  have ha : Continuous a := continuous_const.add (L.continuous.comp (continuous_id.sub continuous_const))
  have hr : Continuous r := hg.sub ha
  have hh : S μ κ g = S μ κ r + S μ κ a := by
    rw [← hk.S_add hr ha]
    simp only [r,sub_add_cancel]
  have hn := hk.norm_fderiv_S (x := x) hr (mul_nonneg hc hk.pos.le) (by
    intro y hy
    rw [mem_closedBall,dist_eq_norm] at hy
    simpa only [r,a,Pi.sub_apply,← sub_sub] using
      (he y (mem_closedBall.mpr (by rwa [dist_eq_norm]))).trans (mul_le_mul_of_nonneg_left hy hc))
  rw [hh,fderiv_add ((hk.smooth_S hr).differentiable (by simp) x)
    ((hk.smooth_S ha).differentiable (by simp) x),kernel_affine hk,add_sub_cancel_right]
  convert hn using 1
  have hh' := hk.pos
  field_simp

theorem kernel_gradient_limit {ρ : ℕ → ℝ} {k : ℕ → E → ℝ}
    (hD : 0 ≤ D) (hk : ∀ n, Kernel μ (ρ n) D (k n)) (hρ : Tendsto ρ atTop (𝓝 0))
    (hg : Continuous g) (hd : DifferentiableAt ℝ g x) :
    Tendsto (fun n => fderiv ℝ (S μ (k n) g) x) atTop (𝓝 (fderiv ℝ g x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c := ε / (D+1)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hd.hasFDerivAt.isLittleO.bound hc)
  filter_upwards [hρ.eventually (gt_mem_nhds hr)] with n hn
  rw [dist_eq_norm]
  apply (kernel_gradient_error (hk n) hg _ hc.le
    (fun _ hy => hb (closedBall_subset_ball hn hy))).trans_lt
  calc
    D * c < (D+1) * c := mul_lt_mul_of_pos_right (lt_add_one _) hc
    _ = ε := by dsimp [c]; field_simp

end ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
