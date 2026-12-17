import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsOrbitDimension
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Interval Classical
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.FinitePlot
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {x : E} {F h : E → ℂ}


/-- The last zero on a segment allows the ordinary mean value estimate
to be used without a differentiability assumption on the zero set. -/
theorem last_zero_bound {f : ℝ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hc : ContinuousOn f (Icc 0 1)) (hz : f 0 = 0)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, f t ≠ 0 → ∃ D, HasDerivAt f D t ∧ ‖D‖ ≤ K) :
    ‖f 1‖ ≤ K := by
  by_cases hf : f 1 = 0
  · simpa [hf] using hK
  let Z := (Icc (0:ℝ) 1) ∩ f ⁻¹' {0}
  have hzC : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨a,ha,hmax⟩ := hzC.exists_isMaxOn ⟨0,⟨le_rfl,zero_le_one⟩,hz⟩ continuousOn_id
  have haz : f a = 0 := ha.2
  have ha1 : a < 1 := ha.1.2.lt_of_ne (by rintro rfl; exact hf haz)
  have h₁ : ∀ᶠ b in 𝓝[>] a, ‖f 1 - f b‖ ≤ K := by
    filter_upwards [Ioc_mem_nhdsGT ha1] with b hb
    have hb0 := ha.1.1.trans hb.1.le
    have h (t : ℝ) (ht : t ∈ Icc b 1) : HasDerivAt f (deriv f t) t ∧ ‖deriv f t‖ ≤ K := by
      have ht' : t ∈ Icc (0:ℝ) 1 := ⟨hb0.trans ht.1,ht.2⟩
      have hn : f t ≠ 0 := fun h => (hb.1.trans_le ht.1).not_ge (hmax (a := t) ⟨ht',h⟩)
      obtain ⟨D,hd,hD⟩ := hd t ht' hn
      rw [hd.deriv]
      exact ⟨hd,hD⟩
    apply (norm_image_sub_le_of_norm_deriv_le_segment' (f' := deriv f)
      (fun t ht => (h t ht).1.hasDerivWithinAt)
      (fun t ht => (h t ⟨ht.1,ht.2.le⟩).2) 1 ⟨hb.2,le_rfl⟩).trans
    exact mul_le_of_le_one_right hK (sub_le_self _ hb0)
  have ht : Tendsto f (𝓝[>] a) (𝓝 (f a)) :=
    (hc a ha.1).mono_left (nhdsWithin_le_of_mem (mem_of_superset
      (Ioc_mem_nhdsGT ha1) (fun _ hb => ⟨ha.1.1.trans hb.1.le,hb.2⟩)))
  have hh := le_of_tendsto ((tendsto_const_nhds (x := f 1)).sub ht).norm h₁
  simpa [haz] using hh

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem flat_at_zero (hc : ∀ᶠ z in 𝓝 x, ContinuousAt F z) (hz : F x = 0)
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 x, F z ≠ 0 →
      DifferentiableAt ℂ F z ∧ ‖fderiv ℂ F z‖ ≤ ε) :
    HasFDerivAt F (0 : E →L[ℂ] ℂ) x := by
  apply hasFDerivAt_iff_isLittleO.mpr
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp (hc.and (hbound ε hε))
  filter_upwards [ball_mem_nhds x hr] with y hy
  simp only [zero_apply,hz,sub_zero]
  let b := fun t : ℝ => x + t • (y - x)
  have db (t : ℝ) : HasDerivAt b (y - x) t := by
    simpa [b] using ((hasDerivAt_id' t).smul_const (y - x)).const_add x
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : b t ∈ ball x r := by
    rw [mem_ball,dist_eq_norm] at hy ⊢
    simp only [b,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hy
  have h1 : b 1 = y := by simp [b]
  rw [show F y = F (b 1) from congrArg F h1.symm]
  refine last_zero_bound (f := F ∘ b) (mul_nonneg hε.le (norm_nonneg _))
    (fun t ht => (((hU (hb t ht)).1).comp (db t).continuousAt).continuousWithinAt)
    (by simp [b,hz]) ?_
  intro t ht hn
  obtain ⟨hd,hbnd⟩ := (hU (hb t ht)).2 hn
  exact ⟨_,(hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (db t),
    (ContinuousLinearMap.le_opNorm (fderiv ℂ F (b t)) (y - x)).trans
      (mul_le_mul_of_nonneg_right hbnd (norm_nonneg _))⟩

end ComplexFiberBundle.Geometry.HodgeVariation.FinitePlot
