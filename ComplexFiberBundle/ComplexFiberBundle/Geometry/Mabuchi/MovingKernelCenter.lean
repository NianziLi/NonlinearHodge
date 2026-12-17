import ComplexFiberBundle.Geometry.Mabuchi.KernelGradientLimit

noncomputable section
open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution NNReal
open NzLean.HolomorphicConnections.FiberSmoothing
open ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
namespace ComplexFiberBundle.Geometry.Mabuchi.BBMoll

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {x : E} {κ : E → ℝ} {h D B : ℝ} {u : E → V}

/-- The center of the affine comparison and the value of its constant
term may depend on the scale. -/
theorem kernel_affine_bound (hk : Kernel μ h D κ) (hu : Continuous u)
    (M : E →L[ℝ] V) (b : V) (hb : 0 ≤ B)
    (he : ∀ y ∈ closedBall x h, ‖u y - b - M (y-x)‖ ≤ B * h) :
    ‖fderiv ℝ (S μ κ u) x - M‖ ≤ D * B := by
  let a := fun y => b + M (y-x)
  let v := u - a
  have ha : Continuous a :=
    continuous_const.add (M.continuous.comp (continuous_id.sub continuous_const))
  have hv : Continuous v := hu.sub ha
  have eq : S μ κ u = S μ κ v + S μ κ a := by
    rw [← hk.S_add hv ha]
    simp only [v,sub_add_cancel]
  have hn := hk.norm_fderiv_S (x := x) hv (mul_nonneg hb hk.pos.le) (by
    intro y hy
    simpa only [v,a,Pi.sub_apply,← sub_sub] using he y hy)
  rw [eq,fderiv_add ((hk.smooth_S hv).differentiable (by simp) x)
    ((hk.smooth_S ha).differentiable (by simp) x),kernel_affine hk,add_sub_cancel_right]
  convert hn using 1
  have hpos := hk.pos
  field_simp

/-- Convolution of a family transformed by linear maps with moving
centers. Only the first derivative at the limiting point is used, and
the extensions may vary at every scale. -/
theorem moving_center_limit {ρ : ℕ → ℝ} {k : ℕ → E → ℝ} {p : E}
    (hk : ∀ j, Kernel μ (ρ j) D (k j)) (hρ : Tendsto ρ atTop (𝓝 0))
    {G : ℕ → E → V} (hG : ∀ j, Continuous (G j))
    {g : E → V} (hg : DifferentiableAt ℝ g p)
    (L : ℕ → E →L[ℝ] E) (c : ℕ → E) {C : ℝ} (hC : 0 < C)
    (hb : ∀ᶠ j in atTop, ∀ y ∈ closedBall (c j) (ρ j),
      dist (L j y) p ≤ C * ρ j ∧ G j y = g (L j y)) :
    Tendsto (fun j => fderiv ℝ (S μ (k j) (G j)) (c j) - (fderiv ℝ g p).comp (L j))
      atTop (𝓝 0) := by
  have hD : 0 ≤ D := by
    have hi : 0 ≤ D / ρ 0 := (integral_nonneg (fun _ => norm_nonneg _)).trans (hk 0).cost
    have hh := mul_nonneg hi (hk 0).pos.le
    rwa [div_mul_cancel₀ _ (hk 0).pos.ne'] at hh
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let b := ε / ((D+1)*C)
  have hb₀ : 0 < b := by unfold b; positivity
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hg.hasFDerivAt.isLittleO.bound hb₀)
  have hm : Tendsto (fun j => C * ρ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hρ.const_mul C
  filter_upwards [hb,hm.eventually (gt_mem_nhds hr)] with j hj hsmall
  let M := fderiv ℝ g p
  let a := g p + M (L j (c j) - p)
  rw [dist_zero_right]
  have he (y : E) (hy : y ∈ closedBall (c j) (ρ j)) :
      ‖G j y - a - (M.comp (L j)) (y - c j)‖ ≤ b * C * ρ j := by
    obtain ⟨ht,he⟩ := hj y hy
    have hr' := hs (mem_ball.mpr (ht.trans_lt hsmall))
    rw [dist_eq_norm] at ht
    unfold a
    rw [he,comp_apply,sub_sub,add_assoc,← map_add,map_sub (L j),
      show L j (c j) - p + (L j y - L j (c j)) = L j y - p by abel,
      ← sub_sub,mul_assoc]
    exact hr'.trans (mul_le_mul_of_nonneg_left ht hb₀.le)
  refine (kernel_affine_bound (hk j) (hG j) (M.comp (L j)) a
    (mul_pos hb₀ hC).le he).trans_lt ?_
  calc
    D * (b * C) < (D+1) * (b * C) :=
      mul_lt_mul_of_pos_right (lt_add_one _) (mul_pos hb₀ hC)
    _ = ε := by unfold b; field_simp

/-- The derivative bound uses only the oscillation of the data on the
kernel support. -/
theorem kernel_oscillation_bound (hk : Kernel μ h D κ) (hu : Continuous u)
    (hb : 0 ≤ B) (he : ∀ y ∈ closedBall x h, dist (u y) (u x) ≤ B * h) :
    ‖fderiv ℝ (S μ κ u) x‖ ≤ D * B := by
  have h₁ := kernel_affine_bound (x := x) hk hu (0 : E →L[ℝ] V) (u x) hb (by
    intro y hy
    simpa only [dist_eq_norm,zero_apply,sub_zero] using he y hy)
  simpa only [sub_zero] using h₁

end ComplexFiberBundle.Geometry.Mabuchi.BBMoll
end
