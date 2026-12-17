import ComplexFiberBundle.Geometry.Mabuchi.LocalKernelDerivative
import ComplexFiberBundle.Geometry.Mabuchi.LocalRoofData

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

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℂ E] in
theorem levi_variation {x y : E} {b : ℝ} (h : dist (A y) (A x) ≤ b) (v : E) :
    A y v (Complex.I • v) ≤ A x v (Complex.I • v) + b * ‖v‖ ^ 2 := by
  have he := (((A y - A x) v).le_opNorm (Complex.I • v)).trans
    (mul_le_mul_of_nonneg_right ((A y - A x).le_opNorm v) (norm_nonneg _))
  rw [norm_smul, Complex.norm_I,one_mul] at he
  have h₀ : ‖A y - A x‖ ≤ b := (dist_eq_norm (A y) (A x)).symm.trans_le h
  rw [Real.norm_eq_abs] at he
  have h' := (le_abs_self _).trans (he.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)) (norm_nonneg _)))
  rw [sub_apply, sub_apply] at h'
  rw [sq,← mul_assoc]
  linarith

/-- Evaluating the two real Hessian entries giving the complex trace along v. -/
def levi_trace (v : E) : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (apply ℝ ℝ v).comp (apply ℝ (E →L[ℝ] ℝ) v) +
  (apply ℝ ℝ (Complex.I • v)).comp (apply ℝ (E →L[ℝ] ℝ) (Complex.I • v))

/-- Transfer a lower bound for the complex Hessian through the convolution.
The loss involves only the oscillation of the background form. -/
theorem kernel_levi {κ : E → ℝ} {x : E} {h R r b : ℝ} {L : ℝ≥0}
    (hk : Kernel μ h R κ) (hr : h < r)
    (g : E → E →L[ℝ] ℝ) (hg : Continuous g) (hl : LipschitzOnWith L g (closedBall x r))
    (ha : ∀ᵐ y ∂μ, y ∈ closedBall x r →
      DifferentiableAt ℝ g y ∧ ∀ v, 0 ≤ 2 * A y v (Complex.I • v) +
        fderiv ℝ g y v v + fderiv ℝ g y (Complex.I • v) (Complex.I • v))
    (hvar : ∀ y ∈ closedBall x h, dist (A y) (A x) ≤ b) (v : E) :
    -2 * (A x v (Complex.I • v) + b * ‖v‖ ^ 2) ≤
      fderiv ℝ (S μ κ g) x v v + fderiv ℝ (S μ κ g) x (Complex.I • v) (Complex.I • v) := by
  let c := -2 * (A x v (Complex.I • v) + b * ‖v‖ ^ 2)
  have hd : ∀ᵐ y ∂μ, y ∈ closedBall x r → DifferentiableAt ℝ g y :=
    ha.mono fun y hy h => (hy h).1
  obtain ⟨hi,he⟩ := kernel_derivative hk hg hr hl hd
  change c ≤ levi_trace v (fderiv ℝ (S μ κ g) x)
  rw [he,← (levi_trace v).integral_comp_comm hi]
  have hleft := (hk.smooth.continuous.integrable_of_hasCompactSupport
    (μ := μ) hk.compact).mul_const c
  have hright := (levi_trace v).integrable_comp hi
  calc
    c = ∫ t, κ t * c ∂μ := by rw [integral_mul_const,hk.mass,one_mul]
    _ ≤ _ := by
      apply integral_mono_ae hleft hright
      filter_upwards [(μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae ha] with t ht
      change κ t * c ≤ levi_trace v (κ t • fderiv ℝ g (x-t))
      rw [map_smul, smul_eq_mul]
      by_cases hz : κ t = 0
      · simp [hz]
      apply mul_le_mul_of_nonneg_left _ (hk.nonneg t)
      have hm := sub_mem_kernel hk hz x
      have hb := (ht (mem_closedBall.mpr (hm.trans hr).le)).2 v
      have h' := levi_variation (hvar (x-t) (mem_closedBall.mpr hm.le)) v
      change -2 * (A x v (Complex.I • v) + b * ‖v‖ ^ 2) ≤
        fderiv ℝ g (x-t) v v + fderiv ℝ g (x-t) (Complex.I • v) (Complex.I • v)
      linarith

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℂ E] in
theorem hess_scale (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (t • f)) x = t • fderiv ℝ (fderiv ℝ f) x := by
  have he : fderiv ℝ (t • f) = t • fderiv ℝ f := by
    funext y
    exact fderiv_const_smul (hf.differentiable (by simp) y) t
  rw [he,fderiv_const_smul ((hf.fderiv_right (by simp) : ContDiff ℝ ∞ (fderiv ℝ f)).differentiable
    (by simp) x)]

end ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
