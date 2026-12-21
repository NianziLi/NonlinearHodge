import NonlinearBKNMorphism.Geometry.Correspondence.SmoothAverages
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Differentiation of local averages

For a centre in the given set, integration is over a fixed compact ball.
The product of the open half-radius ball of centres and this compact
ball stays in the region of continuous differentiability.
-/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff Topology Pointwise

namespace NonlinearBKNMorphism.ProjectiveMonodromy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [MeasurableSpace E]

namespace AveragingKernel

variable [FiniteDimensional ℂ E] {μ : Measure E} {r : ℝ} (k : AveragingKernel μ r)

local instance finiteRealRegular : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E

variable [BorelSpace E] [μ.IsAddHaarMeasure] {K : Set E} {g : E → ℂ}

omit [NormedSpace ℝ E] [NormedSpace ℂ E] [MeasurableSpace E] [BorelSpace E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [μ.IsAddHaarMeasure] in
private theorem mem_sum {x a w : E} (hx : x ∈ K)
    (ha : a ∈ ball x (r / 2)) (hw : w ∈ closedBall 0 (r / 2)) :
    a + w ∈ K + closedBall 0 r := by
  refine ⟨x,hx,a - x + w,?_,by abel_nf⟩
  rw [mem_closedBall_zero_iff]
  rw [mem_ball,dist_eq_norm] at ha
  rw [mem_closedBall_zero_iff] at hw
  exact (norm_add_le _ _).trans (by linarith)

omit [BorelSpace E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [μ.IsAddHaarMeasure] in
private theorem smooth_integrand
    (h : ∀ y ∈ K + closedBall 0 r, ContDiffAt ℝ 1 g y) {x : E} (hx : x ∈ K) :
    ContDiffOn ℝ 1 (Function.uncurry (fun a w => k.φ w • g (a + w)))
      (ball x (r / 2) ×ˢ closedBall 0 (r / 2)) := by
  rintro ⟨a,w⟩ ⟨ha,hw⟩
  have hc : ContDiffAt ℝ 1 k.φ w := (k.smooth.of_le (by simp)).contDiffAt
  exact ((hc.comp (a,w) contDiffAt_snd).smul
    ((h _ (mem_sum hx ha hw)).comp (a,w) (contDiffAt_fst.add contDiffAt_snd))
    ).contDiffWithinAt

theorem contDiffAt_avg (hr : 0 < r) (h : ∀ y ∈ K + closedBall 0 r, ContDiffAt ℝ 1 g y)
    {x : E} (hx : x ∈ K) : ContDiffAt ℝ 1 (k.avg g) x := by
  have hb := isCompact_closedBall (0 : E) (r / 2)
  have H := ContDiffOn.parametric_integral (f := fun a w => k.φ w • g (a + w))
    isOpen_ball hb (Subset.refl _) (k.smooth_integrand h hx) (hb.measure_lt_top (μ := μ)).ne
  unfold avg
  simp_rw [k.integral_eq_ball g]
  exact H.contDiffAt (ball_mem_nhds _ (half_pos hr))

theorem fderiv_avg (hr : 0 < r) (h : ∀ y ∈ K + closedBall 0 r, ContDiffAt ℝ 1 g y)
    {x : E} (hx : x ∈ K) :
    fderiv ℝ (k.avg g) x = ∫ w, k.φ w • fderiv ℝ g (x + w) ∂μ := by
  have hb := isCompact_closedBall (0 : E) (r / 2)
  have H := hasFDerivAt_integral_of_contDiffOn (f := fun a w => k.φ w • g (a + w))
    (ball_mem_nhds x (half_pos hr)) hb (hb.measure_lt_top (μ := μ)).ne (Subset.refl _)
    (k.smooth_integrand h hx)
  unfold avg
  simp_rw [k.integral_eq_ball g]
  rw [H.fderiv,k.integral_eq_ball (fderiv ℝ g)]
  apply setIntegral_congr_fun isClosed_closedBall.measurableSet
  intro w hw
  have hg := (h _ (mem_sum hx (mem_ball_self (half_pos hr)) hw)).differentiableAt one_ne_zero
  have he : HasFDerivAt (fun a : E => a + w) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id _).add_const w
  exact ((hg.hasFDerivAt.comp x he).const_smul (k.φ w)).fderiv

end AveragingKernel

end NonlinearBKNMorphism.ProjectiveMonodromy
