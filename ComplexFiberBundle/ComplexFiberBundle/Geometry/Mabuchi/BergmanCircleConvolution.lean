import Mathlib
import ComplexFiberBundle.Geometry.ParallelTransport.FiberSmoothingConvolution

noncomputable section
open Filter Set Topology Metric MeasureTheory
open scoped ContDiff Convolution Real
open NzLean.HolomorphicConnections.FiberSmoothing
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {h D : ℝ} {κ : E → ℝ} {G : E → ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem kernel_ball_integral (hk : Kernel μ h D κ) (G : E → ℝ) (x : E) :
    S μ κ G x = ∫ y in closedBall (0:E) h, κ y * G (x-y) ∂μ := by
  change (∫ y, κ y * G (x-y) ∂μ) = _
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro y hy
  have he : κ y = 0 := by
    by_contra hn
    exact hy (ball_subset_closedBall (hk.support hn))
  rw [he,zero_mul]

/-- A positive convolution preserves a common circle-mean inequality
on every translated parameter disk that meets its support. -/
theorem kernel_circle (hk : Kernel μ h D κ) (hc : Continuous G) (p : E)
    (γ : ℂ → E) (hg : Continuous γ) (R : ℝ)
    (ha : ∀ y ∈ closedBall (0:E) h, G (p-y) ≤
      Real.circleAverage (fun t => G (p + γ t - y)) 0 R) :
    S μ κ G p ≤ Real.circleAverage (fun t => S μ κ G (p + γ t)) 0 R := by
  let K := closedBall (0:E) h
  let L := Ioc (0:ℝ) (2*π)
  let F := fun (y : E) (θ : ℝ) => κ y * G (p + γ (circleMap 0 R θ) - y)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hp : 0 ≤ 2*π := by positivity
  have hf : Continuous (Function.uncurry F) := by
    have h₁ : Continuous (fun x : E × ℝ => κ x.1) := hk.smooth.continuous.comp continuous_fst
    have h₂ : Continuous (fun x : E × ℝ => γ (circleMap 0 R x.2)) :=
      hg.comp ((continuous_circleMap 0 R).comp continuous_snd)
    exact h₁.mul (hc.comp ((continuous_const.add h₂).sub continuous_fst))
  have hi : Integrable (Function.uncurry F) ((μ.restrict K).prod (volume.restrict L)) := by
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (μ := μ.prod volume) (hK.prod isCompact_Icc)).mono_set
      (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)
  have hi₀ : IntegrableOn (fun y => κ y * G (p-y)) K μ :=
    (show Continuous (fun y => κ y * G (p-y)) from
      hk.smooth.continuous.mul (hc.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact hK
  have hi₁ : IntegrableOn (fun y => (2*π)⁻¹ * ∫ θ in L, F y θ) K μ :=
    hi.integral_prod_left.const_mul _
  have hleft (y : E) (hy : y ∈ K) : κ y * G (p-y) ≤ (2*π)⁻¹ * ∫ θ in L, F y θ := by
    have hm := mul_le_mul_of_nonneg_left (ha y hy) (hk.nonneg y)
    rw [Real.circleAverage_def,smul_eq_mul,intervalIntegral.integral_of_le hp] at hm
    unfold F L
    rw [integral_const_mul,mul_left_comm]
    exact hm
  have hn := setIntegral_mono_on hi₀ hi₁ hK.measurableSet hleft
  rw [integral_const_mul,integral_integral_swap hi] at hn
  rw [kernel_ball_integral hk,Real.circleAverage_def,smul_eq_mul,
    intervalIntegral.integral_of_le hp]
  simp_rw [kernel_ball_integral hk]
  exact hn

/-- Extend only from a closed collar of the given compact set and
choose a convolution scale small enough to stay within this collar. -/
theorem kernel_local_approximation {K O : Set E}
    (μ : Measure E) [μ.IsAddHaarMeasure] (hK : IsCompact K) (ho : IsOpen O) (hs : K ⊆ O)
    (hc : ContinuousOn G O) {ε : ℝ} (he : 0 < ε) :
    ∃ (h D : ℝ) (κ F : E → ℝ), Kernel μ h D κ ∧ Continuous F ∧
      ∀ p ∈ K, |S μ κ F p - G p| ≤ ε ∧
        ∀ q ∈ closedBall p (2*h), q ∈ O ∧ F q = G q := by
  obtain ⟨r,hr,hsub⟩ := hK.exists_cthickening_subset_open ho hs
  let T := cthickening r K
  have ht : IsCompact T := hK.cthickening
  let f : C(T,ℝ) := ⟨T.domRestrict G, continuousOn_iff_continuous_domRestrict.mp (hc.mono hsub)⟩
  obtain ⟨F,hF⟩ := ContinuousMap.exists_restrict_eq ht.isClosed f
  have hfg (q : E) (hq : q ∈ T) : F q = G q := DFunLike.congr_fun hF ⟨q,hq⟩
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (ht.uniformContinuousOn_of_continuous F.continuous.continuousOn) ε he
  let h := min (r/2) δ
  have hh : 0 < h := lt_min (half_pos hr) hδ
  obtain ⟨D,_,hD⟩ := kernel_scale_family μ
  obtain ⟨κ,hκ⟩ := hD h hh
  refine ⟨h,D,κ,F,hκ,F.continuous,?_⟩
  intro p hp
  have hpt : p ∈ T := self_subset_cthickening K hp
  have hball : closedBall p (2*h) ⊆ T := by
    refine (closedBall_subset_closedBall ?_).trans (closedBall_subset_cthickening hp r)
    linarith [show h ≤ r/2 from min_le_left _ _]
  refine ⟨?_,fun q hq => ⟨hsub (hball hq),hfg q (hball hq)⟩⟩
  rw [← hfg p hpt,← Real.dist_eq]
  refine dist_convolution_le he.le hκ.support hκ.nonneg hκ.mass F.continuous.aestronglyMeasurable ?_
  intro y hy
  have hy' : y ∈ T := hball (mem_closedBall.mpr ((mem_ball.mp hy).le.trans (by linarith)))
  exact (hu y hy' p hpt ((mem_ball.mp hy).trans_le (min_le_right _ _))).le

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
