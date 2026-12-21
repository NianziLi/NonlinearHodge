import NonlinearBKNMorphism.Analysis.ComplexAnalysis.ComplexRadialPrimitive
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexCauchyEstimate
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Radial integration and holomorphic dependence on parameters -/

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Interval

namespace NonlinearHodge.PaperGeometry.ComplexODE

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Radial integration in complex time, keeping the parameter fixed. -/
def parameterPrimitive (f : ℂ × Y → E) (q : ℂ × Y) : E :=
  radialPrimitive (fun z => f (z, q.2)) q.1

private def timeScale (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (t : ℝ) : (ℂ × Y) →L[ℂ] (ℂ × Y) :=
  (t : ℂ) • ((ContinuousLinearMap.inl ℂ ℂ Y).comp (ContinuousLinearMap.fst ℂ ℂ Y)) +
    (ContinuousLinearMap.inr ℂ ℂ Y).comp (ContinuousLinearMap.snd ℂ ℂ Y)

private theorem timeScale_apply (t : ℝ) (q : ℂ × Y) :
    timeScale Y t q = ((t : ℂ) * q.1, q.2) := by
  simp [timeScale, smul_eq_mul]

private theorem continuous_timeScale : Continuous (timeScale Y) :=
  (Complex.continuous_ofReal.smul continuous_const).add continuous_const

private theorem timeScale_mem {r : ℝ} {U : Set Y} {q : ℂ × Y}
    (hq : q ∈ ball (0 : ℂ) r ×ˢ U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    timeScale Y t q ∈ ball (0 : ℂ) r ×ˢ U := by
  rw [timeScale_apply]
  refine ⟨?_, hq.2⟩
  have hnorm : ‖q.1‖ < r := by simpa [mem_ball, dist_zero_right] using hq.1
  rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hnorm

set_option maxHeartbeats 900000 in
/-- The radial primitive of a jointly holomorphic integrand is jointly
holomorphic in complex time and the parameter. -/
theorem differentiableOn_parameterPrimitive [ProperSpace Y]
    {r : ℝ} {U : Set Y} (oU : IsOpen U) {f : ℂ × Y → E}
    (hf : ContDiffOn ℂ 1 f (ball (0 : ℂ) r ×ˢ U)) :
    DifferentiableOn ℂ (parameterPrimitive f) (ball (0 : ℂ) r ×ˢ U) := by
  let D := ball (0 : ℂ) r ×ˢ U
  have oD : IsOpen D := isOpen_ball.prod oU
  intro q hq
  let F (x : ℂ × Y) (t : ℝ) := f (timeScale Y t x)
  let FD (x : ℂ × Y) (t : ℝ) := (fderiv ℂ f (timeScale Y t x)).comp (timeScale Y t)
  let scale := fun a : (ℂ × Y) × ℝ => timeScale Y a.2 a.1
  have cs : Continuous scale := ((continuous_timeScale (Y := Y)).comp continuous_snd).clm_apply continuous_fst
  have cF (x : ℂ × Y) (hx : x ∈ D) : ContinuousOn (F x) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hf.continuousOn.comp (cs.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun t ht => timeScale_mem hx ht)
  have cFD (x : ℂ × Y) (hx : x ∈ D) : ContinuousOn (FD x) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hf.continuousOn_fderiv_of_isOpen oD le_rfl).comp
      (cs.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun t ht => timeScale_mem hx ht)).clm_comp (continuous_timeScale (Y := Y)).continuousOn
  obtain ⟨ε, hε, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (oD.mem_nhds hq)
  let K := closedBall q ε ×ˢ Icc (0 : ℝ) 1
  have comp : IsCompact K := (isCompact_closedBall q ε).prod isCompact_Icc
  have cBound : ContinuousOn (fun p : (ℂ × Y) × ℝ => FD p.1 p.2) K :=
    ((hf.continuousOn_fderiv_of_isOpen oD le_rfl).comp cs.continuousOn
      (fun p (hp : p ∈ K) => timeScale_mem (sub hp.1) hp.2)).clm_comp
      ((continuous_timeScale (Y := Y)).comp continuous_snd).continuousOn
  obtain ⟨M, hM⟩ := comp.bddAbove_image cBound.norm
  have times {t : ℝ} (ht : t ∈ uIoc (0 : ℝ) 1) : t ∈ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one] at ht
    exact ⟨ht.1.le, ht.2⟩
  have dI : HasFDerivAt (fun x => ∫ t : ℝ in (0 : ℝ)..1, F x t)
      (∫ t : ℝ in (0 : ℝ)..1, FD q t) q := by
    apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := F) (bound := fun _ => M) (F' := FD) (ball_mem_nhds q hε)
    · filter_upwards [oD.mem_nhds hq] with x hx
      exact (cF x hx).aestronglyMeasurable measurableSet_uIcc
        |>.mono_measure (Measure.restrict_mono uIoc_subset_uIcc le_rfl)
    · exact (cF q hq).intervalIntegrable
    · exact (cFD q hq).aestronglyMeasurable_of_isCompact isCompact_uIcc measurableSet_uIcc
        |>.mono_measure (Measure.restrict_mono uIoc_subset_uIcc le_rfl)
    · filter_upwards with t ht x hx
      have hxt : (x, t) ∈ K := ⟨ball_subset_closedBall hx, times ht⟩
      have inImage : ‖FD x t‖ ∈ (fun p : (ℂ × Y) × ℝ => ‖FD p.1 p.2‖) '' K :=
        ⟨(x, t), hxt, rfl⟩
      exact hM inImage
    · exact intervalIntegrable_const
    · filter_upwards with t ht x hx
      have hst := timeScale_mem (sub (ball_subset_closedBall hx)) (times ht)
      exact ((hf.differentiableOn (by decide)).differentiableAt (oD.mem_nhds hst)).hasFDerivAt.comp x
        (timeScale Y t).hasFDerivAt
  have fstHol : DifferentiableAt ℂ (Prod.fst : ℂ × Y → ℂ) q := differentiableAt_fst
  have result : DifferentiableAt ℂ (fun x => x.1 • ∫ t : ℝ in (0 : ℝ)..1, F x t) q :=
    fstHol.smul dI.differentiableAt
  refine result.differentiableWithinAt.congr ?_ ?_
  · intro x hx
    simp only [parameterPrimitive, radialPrimitive, F, timeScale_apply]
  · simp only [parameterPrimitive, radialPrimitive, F, timeScale_apply]

end NonlinearHodge.PaperGeometry.ComplexODE

namespace NonlinearHodge.PaperGeometry.MultiComplexRegularity

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Uniform summable bounds preserve joint complex differentiability,
by a local Cauchy estimate for each derivative. -/
theorem differentiableOn_tsum_of_summable_norm {D : Set E}
    (oD : IsOpen D) {f : ι → E → F} {m : ι → ℝ} (summ : Summable m)
    (hm : ∀ i x, x ∈ D → ‖f i x‖ ≤ m i) (hol : ∀ i, DifferentiableOn ℂ (f i) D) :
    DifferentiableOn ℂ (fun x => ∑' i, f i x) D := by
  intro x hx
  obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (oD.mem_nhds hx)
  let d := r / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hs (y : E) (hy : y ∈ ball x d) : closedBall y d ⊆ D := by
    intro z hz
    apply sub
    exact mem_closedBall.mpr ((dist_triangle z y x).trans (by
      have h₁ := mem_closedBall.mp hz
      have h₂ := (mem_ball.mp hy).le
      dsimp [d] at h₁ h₂
      linarith))
  have hc (i : ι) (y : E) (hy : y ∈ ball x d) : ‖fderiv ℂ (f i) y‖ ≤ m i / d :=
    norm_fderiv_le_of_sphere hd ((norm_nonneg _).trans (hm i x hx))
      (fun z hz => (hol i).differentiableAt (oD.mem_nhds (hs y hy hz)))
      (fun z hz => hm i z (hs y hy (sphere_subset_closedBall hz)))
  have src : ball x d ⊆ D := fun y hy => hs y hy (mem_closedBall_self hd.le)
  exact (hasFDerivAt_tsum_of_isPreconnected (summ.div_const d) isOpen_ball
    (convex_ball x d).isPreconnected
    (fun i y hy => ((hol i).differentiableAt (oD.mem_nhds (src hy))).hasFDerivAt)
    hc (mem_ball_self hd) (summ.of_norm_bounded (fun i => hm i x hx))
    (mem_ball_self hd)).differentiableAt.differentiableWithinAt

end NonlinearHodge.PaperGeometry.MultiComplexRegularity
