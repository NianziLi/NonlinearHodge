import ComplexFiberBundle.Geometry.Mabuchi.WeakSlopeCutoff

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

private theorem product_integral {w p : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ p t)
    (hdp : ContinuousOn (deriv p) (Icc (0:ℝ) 1)) :
    IntervalIntegrable (fun t => deriv w t * p t + w t * deriv p t) volume 0 1 ∧
      (∫ t in (0:ℝ)..1, deriv w t * p t + w t * deriv p t) = w 1 * p 1 - w 0 * p 0 := by
  have cp : ContinuousOn p (Icc (0:ℝ) 1) :=
    fun t ht => (hp t ht).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun t => deriv w t * p t + w t * deriv p t) volume 0 1 :=
    (((hw.continuous_deriv (by simp)).continuousOn.mul cp).add
      (hw.continuous.continuousOn.mul hdp)).intervalIntegrable_of_Icc zero_le_one
  refine ⟨hi,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => w t * p t) ?_ hi⟩
  rw [uIcc_of_le zero_le_one]
  intro t ht
  exact ((hw.differentiable (by simp) t).hasDerivAt.mul (hp t ht).hasDerivAt)

/-- An upper estimate for the weak variation tested against two endpoint layers.
Only differentiability on the closed interval and continuity there of the derivatives
are needed for the supporting functions. -/
theorem EndCut.bound {δ L R : ℝ} (c : EndCut δ) {f b l r : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1))
    (hl : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ l t)
    (hr : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ r t)
    (hdl : ContinuousOn (deriv l) (Icc 0 1)) (hdr : ContinuousOn (deriv r) (Icc 0 1))
    (hleft : ∀ t ∈ Icc (0:ℝ) 1, l t ≤ f t) (hright : ∀ t ∈ Icc (0:ℝ) 1, r t ≤ f t)
    (h₀ : ∀ t ∈ Icc (0:ℝ) 1, t < δ → L ≤ deriv l t + b t)
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, 1-t < δ → deriv r t + b t ≤ R) :
    (∫ t in (0:ℝ)..1, deriv (deriv c.χ) t * f t) +
      deriv c.χ 0 * f 0 - deriv c.χ 1 * f 1 - (∫ t in (0:ℝ)..1, deriv c.χ t * b t) ≤
      (f 0 - l 0) + (f 1 - r 1) + (R - L) * (∫ t in (0:ℝ)..1, c.u t) := by
  obtain ⟨hiu,heu⟩ := product_integral c.su hl hdl
  obtain ⟨hiv,hev⟩ := product_integral c.sv hr hdr
  have hiR : IntervalIntegrable (fun t => c.v t * R) volume 0 1 :=
    (c.sv.continuous.mul continuous_const).intervalIntegrable _ _
  have hiL : IntervalIntegrable (fun t => c.u t * L) volume 0 1 :=
    (c.su.continuous.mul continuous_const).intervalIntegrable _ _
  have hχ := (contDiff_infty_iff_deriv.mp c.smooth).2
  have hif : IntervalIntegrable (fun t => deriv (deriv c.χ) t * f t) volume 0 1 :=
    ((hχ.continuous_deriv (by simp)).continuousOn.mul hf).intervalIntegrable_of_Icc zero_le_one
  have hib : IntervalIntegrable (fun t => deriv c.χ t * b t) volume 0 1 :=
    (hχ.continuous.continuousOn.mul hb).intervalIntegrable_of_Icc zero_le_one
  have hpt (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      deriv (deriv c.χ) t * f t - deriv c.χ t * b t ≤
      (deriv c.u t * l t + c.u t * deriv l t - (deriv c.v t * r t + c.v t * deriv r t)) +
        (c.v t * R - c.u t * L) := by
    have hu : c.u t * L ≤ c.u t * (deriv l t + b t) := by
      rcases lt_or_ge t δ with h|h
      · exact mul_le_mul_of_nonneg_left (h₀ t ht h) (c.nu t)
      · simp [c.farLeft t h]
    have hv : c.v t * (deriv r t + b t) ≤ c.v t * R := by
      rcases lt_or_ge (1-t) δ with h|h
      · exact mul_le_mul_of_nonneg_left (h₁ t ht h) (c.nv t)
      · simp [c.farRight t h]
    have hu' := mul_le_mul_of_nonpos_left (hleft t ht) (c.du t)
    have hv' := mul_le_mul_of_nonneg_left (hright t ht) (c.dv t)
    have hder : deriv (fun s => c.u s - c.v s) t = deriv c.u t - deriv c.v t :=
      ((c.su.differentiable (by simp) t).hasDerivAt.sub
        (c.sv.differentiable (by simp) t).hasDerivAt).deriv
    rw [c.slope,hder]
    linarith only [hu,hv,hu',hv']
  have hint := intervalIntegral.integral_mono_on zero_le_one (hif.sub hib)
    ((hiu.sub hiv).add (hiR.sub hiL)) hpt
  rw [intervalIntegral.integral_sub hif hib,
    intervalIntegral.integral_add (hiu.sub hiv) (hiR.sub hiL),
    intervalIntegral.integral_sub hiu hiv,heu,hev,
    intervalIntegral.integral_sub hiR hiL,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
    c.weight,c.u₁,c.v₁,c.u₀,c.v₀] at hint
  have h₀' : deriv c.χ 0 = 1 := by simp [c.slope,c.u₀,c.v₀]
  have h₁' : deriv c.χ 1 = -1 := by simp [c.slope,c.u₁,c.v₁]
  rw [h₀',h₁']
  linarith only [hint]


end ComplexFiberBundle.Geometry.Mabuchi.BB
end
