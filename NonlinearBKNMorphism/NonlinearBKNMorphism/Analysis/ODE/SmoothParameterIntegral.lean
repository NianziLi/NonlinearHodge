import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Smooth dependence of integrals over a fixed compact interval -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Interval Topology

namespace NonlinearHodge.PaperGeometry

universe u
variable {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
theorem hasFDerivAt_parameterIntervalIntegral (F : X × ℝ → Y) (hF : ContDiff ℝ 1 F)
    (a b : ℝ) (x : X) :
    HasFDerivAt (fun y => ∫ t in a..b, F (y,t))
      (∫ t in a..b, (fderiv ℝ F (x,t)).comp (ContinuousLinearMap.inl ℝ X ℝ)) x := by
  let D (p : X × ℝ) := (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ X ℝ)
  have continuity : Continuous D := (hF.continuous_fderiv one_ne_zero).clm_comp continuous_const
  let K := closedBall x 1 ×ˢ uIcc a b
  have compact : IsCompact K := (isCompact_closedBall x 1).prod isCompact_uIcc
  obtain ⟨M,hM⟩ := compact.bddAbove_image continuity.norm.continuousOn
  have parameter (y : X) : Continuous (fun t : ℝ => (y,t)) :=
    continuous_const.prodMk continuous_id
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := ball x 1) (bound := fun _ => M) (F' := fun y t => D (y,t)) (ball_mem_nhds x zero_lt_one)
  · exact Eventually.of_forall fun y =>
      (hF.continuous.comp (parameter y)).aestronglyMeasurable
  · exact (hF.continuous.comp (parameter x)).intervalIntegrable _ _
  · exact (continuity.comp (parameter x)).aestronglyMeasurable
  · filter_upwards with t ht y hy
    exact hM ⟨(y,t), ⟨ball_subset_closedBall hy,uIoc_subset_uIcc ht⟩, rfl⟩
  · exact intervalIntegrable_const
  · filter_upwards with t ht y hy
    have d : HasFDerivAt (fun q : X => (q,t)) (ContinuousLinearMap.inl ℝ X ℝ) y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
    exact (hF.differentiable one_ne_zero (y,t)).hasFDerivAt.comp y d

/-- A smooth integrand over a fixed compact interval gives a smooth
function of the finite-dimensional parameters. -/
theorem contDiff_parameterIntervalIntegral (F : X × ℝ → Y) (hF : ContDiff ℝ ∞ F)
    (a b : ℝ) :
    ContDiff ℝ ∞ (fun x => ∫ t in a..b, F (x,t)) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing Y with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x =>
      (hasFDerivAt_parameterIntervalIntegral F (hF.of_le (by simp)) a b x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_parameterIntervalIntegral F (hF.of_le (by simp)) a b x).differentiableAt,
      by simp, ?_⟩
    let D (p : X × ℝ) := (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ X ℝ)
    have hD : ContDiff ℝ ∞ D :=
      ((contDiff_infty_iff_fderiv.mp hF).2).clm_comp contDiff_const
    have eq : fderiv ℝ (fun x => ∫ t in a..b, F (x,t)) = fun x => ∫ t in a..b, D (x,t) := by
      funext x
      exact (hasFDerivAt_parameterIntervalIntegral F (hF.of_le (by simp)) a b x).fderiv
    rw [eq]
    exact ih D hD

end NonlinearHodge.PaperGeometry