import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith

/-! # A rescaled smooth positive convolution kernel -/

noncomputable section
open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution

namespace NzLean.HolomorphicConnections.FiberSmoothing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Normalization, support and the first derivative cost of smoothing
at spatial scale h. -/
structure Kernel (μ : Measure E) (h D : ℝ) (κ : E → ℝ) : Prop where
  pos : 0 < h
  nonneg : ∀ x, 0 ≤ κ x
  smooth : ContDiff ℝ ∞ κ
  compact : HasCompactSupport κ
  support : Function.support κ ⊆ ball 0 h
  mass : ∫ x, κ x ∂μ = 1
  cost : (∫ x, ‖fderiv ℝ κ x‖ ∂μ) ≤ D / h

def rescale (h : ℝ) (κ : E → ℝ) (x : E) : ℝ :=
  (h ^ Module.finrank ℝ E)⁻¹ * κ (h⁻¹ • x)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem rescale_derivative {h : ℝ} (hh : 0 < h) {κ : E → ℝ} (hk : ContDiff ℝ ∞ κ) (x : E) :
    ‖fderiv ℝ (rescale h κ) x‖ =
      (h ^ Module.finrank ℝ E)⁻¹ * (h⁻¹ * ‖fderiv ℝ κ (h⁻¹ • x)‖) := by
  let g := h⁻¹ • ContinuousLinearMap.id ℝ E
  have d := ((hk.differentiable (by simp) (g x)).hasFDerivAt.comp x g.hasFDerivAt).const_smul
    (h ^ Module.finrank ℝ E)⁻¹
  have he : fderiv ℝ (rescale h κ) x =
      (h ^ Module.finrank ℝ E)⁻¹ • h⁻¹ • fderiv ℝ κ (h⁻¹ • x) := by
    refine d.fderiv.trans ?_
    apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply,comp_apply,g,id_apply,map_smul]
  rw [he, norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by positivity),abs_of_pos (by positivity)]

theorem rescale_kernel {h : ℝ} (hh : 0 < h) {κ : E → ℝ}
    (hp : ∀ x, 0 ≤ κ x) (hk : ContDiff ℝ ∞ κ)
    (hs : Function.support κ ⊆ ball 0 1) (hm : ∫ x, κ x ∂μ = 1) :
    Kernel μ h (∫ x, ‖fderiv ℝ κ x‖ ∂μ) (rescale h κ) := by
  have hne : h ^ Module.finrank ℝ E ≠ 0 := by positivity
  have hb : Function.support (rescale h κ) ⊆ ball 0 h := by
    intro x hx
    have he : h⁻¹ • x ∈ Function.support κ := by
      intro h₀
      exact hx (by rw [rescale,h₀,mul_zero])
    have h' := hs he
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_lt_iff₀ hh,mul_one] at h'
    rwa [mem_ball,dist_zero_right]
  have hz : HasCompactSupport (rescale h κ) :=
    (isCompact_closedBall (0:E) h).of_isClosed_subset isClosed_closure
      (closure_minimal (hb.trans ball_subset_closedBall) isClosed_closedBall)
  refine ⟨hh,fun x => mul_nonneg (by positivity) (hp _),?_,hz,hb,?_,?_⟩
  · exact contDiff_const.mul (hk.comp (contDiff_const.smul contDiff_id))
  · unfold rescale
    rw [integral_const_mul,μ.integral_comp_inv_smul_of_nonneg κ hh.le,hm,
      smul_eq_mul,mul_one,inv_mul_cancel₀ hne]
  · simp_rw [rescale_derivative hh hk]
    rw [integral_const_mul,integral_const_mul,
      μ.integral_comp_inv_smul_of_nonneg (fun x => ‖fderiv ℝ κ x‖) hh.le,
      smul_eq_mul,mul_left_comm _ h⁻¹,← mul_assoc (h ^ Module.finrank ℝ E)⁻¹,
      inv_mul_cancel₀ hne,one_mul,div_eq_inv_mul]

theorem kernel_scale_family (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, 0 < h → ∃ κ, Kernel μ h D κ := by
  let φ : ContDiffBump (0:E) := ⟨1/2,1,by norm_num,by norm_num⟩
  refine ⟨∫ x, ‖fderiv ℝ (φ.normed μ) x‖ ∂μ,
    integral_nonneg (fun _ => norm_nonneg _),fun h hh => ⟨rescale h (φ.normed μ),?_⟩⟩
  exact rescale_kernel hh φ.nonneg_normed φ.contDiff_normed φ.support_normed_eq.subset
    φ.integral_normed


end NzLean.HolomorphicConnections.FiberSmoothing
