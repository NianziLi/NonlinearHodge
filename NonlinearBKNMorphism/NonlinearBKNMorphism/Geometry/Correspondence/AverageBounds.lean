import NonlinearBKNMorphism.Geometry.Correspondence.SmoothAverages
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform bounds for smooth averages

The same bound on the density and its first derivative works for every
compact set, and does not depend on the function being averaged.
-/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff Topology Pointwise

namespace NonlinearBKNMorphism.ProjectiveMonodromy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [MeasurableSpace E]

namespace AveragingKernel

variable [FiniteDimensional ℂ E] {μ : Measure E} {r : ℝ} (k : AveragingKernel μ r)

local instance realFinite : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E

theorem compactSupport : HasCompactSupport k.φ :=
  (isCompact_closedBall 0 (r / 2)).of_isClosed_subset (isClosed_tsupport _)
    (k.support.trans ball_subset_closedBall)

private theorem exists_bound :
    ∃ C : ℝ, 0 < C ∧ (∀ w, ‖k.φ w‖ ≤ C) ∧ (∀ w, ‖fderiv ℝ k.φ w‖ ≤ C) := by
  obtain ⟨C,hC⟩ := k.compactSupport.exists_bound_of_continuous k.smooth.continuous
  obtain ⟨D,hD⟩ := (k.compactSupport.fderiv ℝ).exists_bound_of_continuous
    (k.smooth.continuous_fderiv (by simp))
  refine ⟨max 1 (max C D), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_, ?_⟩
  · exact fun w => (hC w).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact fun w => (hD w).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- A positive uniform bound for the density and its derivative. -/
def bound : ℝ := k.exists_bound.choose

theorem bound_pos : 0 < k.bound := k.exists_bound.choose_spec.1

theorem norm_le (w : E) : ‖k.φ w‖ ≤ k.bound := k.exists_bound.choose_spec.2.1 w

theorem norm_sub_le (x y z : E) :
    ‖k.φ (z - y) - k.φ (z - x)‖ ≤ k.bound * ‖y - x‖ := by
  have h := (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => k.smooth.differentiable (by simp) w)
    (fun w _ => k.exists_bound.choose_spec.2.2 w)
    (mem_univ (z - x)) (mem_univ (z - y))
  rwa [sub_sub_sub_cancel_left,norm_sub_rev x y] at h

variable [BorelSpace E] [μ.IsAddHaarMeasure] {K : Set E} {g : E → ℂ}

theorem norm_integral_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → F} (hr : 0 < r) (hK : IsCompact K)
    (hg : ContinuousOn G (K + closedBall 0 r)) {x : E} (hx : x ∈ K) :
    ‖∫ w, k.φ w • G (x + w) ∂μ‖ ≤ k.bound * ∫ z in K + closedBall 0 r, ‖G z‖ ∂μ := by
  rw [k.integral_eq_translate G hr hx, ← integral_const_mul]
  have hi := hg.norm.integrableOn_compact (μ := μ) (hK.add (isCompact_closedBall _ _))
  refine norm_integral_le_of_norm_le (hi.const_mul _) (Eventually.of_forall fun z => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (k.norm_le _) (norm_nonneg _)

theorem norm_avg_le (hr : 0 < r) (hK : IsCompact K)
    (h : ∀ y ∈ K + closedBall 0 r, ContDiffAt ℝ 1 g y) {x : E} (hx : x ∈ K) :
    ‖k.avg g x‖ ≤ k.bound * ∫ z in K + closedBall 0 r, ‖g z‖ ∂μ :=
  k.norm_integral_le hr hK (fun y hy => (h y hy).continuousAt.continuousWithinAt) hx

theorem norm_avg_sub_le (hr : 0 < r) (hK : IsCompact K)
    (h : ∀ y ∈ K + closedBall 0 r, ContDiffAt ℝ 1 g y) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    ‖k.avg g y - k.avg g x‖ ≤ k.bound * ‖y - x‖ * ∫ z in K + closedBall 0 r, ‖g z‖ ∂μ := by
  have hJ := hK.add (isCompact_closedBall (0 : E) r)
  have hg : ContinuousOn g (K + closedBall 0 r) :=
    fun z hz => (h z hz).continuousAt.continuousWithinAt
  have hi (a : E) : IntegrableOn (fun z => k.φ (z - a) • g z) (K + closedBall 0 r) μ :=
    ((k.smooth.continuous.comp (continuous_id.sub continuous_const)).continuousOn.smul hg
      ).integrableOn_compact hJ
  unfold avg
  rw [k.integral_eq_translate g hr hy,k.integral_eq_translate g hr hx,
    ← integral_sub (hi y) (hi x), ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((hg.norm.integrableOn_compact hJ).const_mul _) (Eventually.of_forall fun z => ?_)
  rw [← sub_smul,norm_smul]
  exact mul_le_mul_of_nonneg_right (k.norm_sub_le x y z) (norm_nonneg _)

end AveragingKernel

end NonlinearBKNMorphism.ProjectiveMonodromy
