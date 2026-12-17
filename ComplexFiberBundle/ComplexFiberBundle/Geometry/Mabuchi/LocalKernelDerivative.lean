import Mathlib
import ComplexFiberBundle.Geometry.ParallelTransport.FiberSmoothingConvolution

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

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem sub_mem_kernel (hk : Kernel μ h D κ) {t : E} (ht : κ t ≠ 0) (x : E) :
    dist (x-t) x < h := by
  have hm := hk.support (show t ∈ Function.support κ from ht)
  rw [mem_ball,dist_zero_right] at hm
  simpa only [dist_eq_norm,sub_right_comm x t x,sub_self,zero_sub,norm_neg] using hm

/-- Differentiate a local Lipschitz function under the smoothing integral
using its almost everywhere derivative. -/
theorem kernel_derivative (hk : Kernel μ h D κ) (hg : Continuous g)
    {r : ℝ} {L : ℝ≥0} (hr : h < r)
    (hl : LipschitzOnWith L g (closedBall x r))
    (ha : ∀ᵐ y ∂μ, y ∈ closedBall x r → DifferentiableAt ℝ g y) :
    Integrable (fun t => κ t • fderiv ℝ g (x - t)) μ ∧
      fderiv ℝ (S μ κ g) x = ∫ t, κ t • fderiv ℝ g (x - t) ∂μ := by
  let b := fun t => κ t * (L : ℝ)
  let G := fun y t => κ t • g (y - t)
  let T := fun t => κ t • fderiv ℝ g (x - t)
  have hi : Integrable b μ :=
    (hk.smooth.continuous.integrable_of_hasCompactSupport hk.compact).mul_const _
  have hs : ball x (r-h) ∈ 𝓝 x := ball_mem_nhds _ (sub_pos.mpr hr)
  have hc (y : E) : Continuous (G y) :=
    hk.smooth.continuous.smul (hg.comp (continuous_const.sub continuous_id))
  have hgi : Integrable (G x) μ :=
    (hk.compact.convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
      hk.smooth.continuous.locallyIntegrable hg x).integrable
  have ht : AEStronglyMeasurable T μ := by
    have hm := (measurable_fderiv ℝ g).comp
      (measurable_const (a := x) |>.sub measurable_id)
    exact hk.smooth.continuous.aestronglyMeasurable.smul hm.aestronglyMeasurable
  have hel : ∀ᵐ t ∂μ, ∀ y ∈ ball x (r-h), ‖G y t - G x t‖ ≤ b t * ‖y-x‖ := by
    filter_upwards with t y hy
    by_cases hz : κ t = 0
    · simp [G,hz,b]
    have hx := sub_mem_kernel hk hz x
    have hy' : y-t ∈ closedBall x r := by
      apply mem_closedBall.mpr
      apply (dist_triangle (y-t) y x).trans
      have he := sub_mem_kernel hk hz y
      rw [mem_ball] at hy
      linarith
    have he := hl.dist_le_mul _ hy' _ (mem_closedBall.mpr (hx.trans hr).le)
    rw [dist_sub_right,dist_eq_norm,dist_eq_norm] at he
    simp only [G,b,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hk.nonneg t),mul_assoc]
    exact mul_le_mul_of_nonneg_left he (hk.nonneg t)
  have hd : ∀ᵐ t ∂μ, HasFDerivAt (fun y => G y t) (T t) x := by
    filter_upwards [(μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae ha] with t h
    by_cases hz : κ t = 0
    · simp only [G,T,hz,zero_smul]
      exact hasFDerivAt_const _ _
    have dh := (h (mem_closedBall.mpr ((sub_mem_kernel hk hz x).trans hr).le)).hasFDerivAt
    exact (dh.comp x ((hasFDerivAt_id x).sub_const t)).const_smul (κ t)
  have H := hasFDerivAt_integral_of_dominated_loc_of_lip' (F := G)
    hs (fun y _ => (hc y).aestronglyMeasurable) hgi ht hel hi hd
  exact ⟨H.1,H.2.fderiv⟩

end ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
