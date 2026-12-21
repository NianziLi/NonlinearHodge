import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrozenInterior
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrozenSpatial

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem space_smooth (A : E → E ≃L[ℝ] E) {s : ℝ} (hs : 0 < s) (y : E) :
    ContDiff ℝ ∞ (fun z => frozen A s z y) :=
  contDiff_iff_contDiffAt.mpr fun x => (frozen_smooth A hs x y).comp
    (f := fun z => (z,s)) x (contDiffAt_id.prodMk contDiffAt_const)

theorem frozen_second_smul (A : E → E ≃L[ℝ] E) {s : ℝ} (hs : 0 < s) (x y : E) (v : F) :
    fderiv ℝ (fderiv ℝ (fun z => frozen A s z y • v)) x =
      ((ContinuousLinearMap.smulRightL ℝ E F).flip v).comp
        (fderiv ℝ (fderiv ℝ (fun z => frozen A s z y)) x) := by
  have h := space_smooth A hs y
  let S := (ContinuousLinearMap.smulRightL ℝ E F).flip v
  have he : fderiv ℝ (fun z => frozen A s z y • v) =
      S ∘ fderiv ℝ (fun z => frozen A s z y) :=
    funext fun r => fderiv_smul_const (h.differentiable (by simp) r) v
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  rw [he]
  exact (S.hasFDerivAt.comp x hd.hasFDerivAt).fderiv

theorem frozen_time_smul (A : E → E ≃L[ℝ] E) {s : ℝ} (hs : 0 < s) (x y : E) (v : F) :
    deriv (fun a => frozen A a x y • v) s =
      deriv (fun a => frozen A a x y) s • v := by
  have h := frozen_time (stdOrthonormalBasis ℝ E) A hs x y
  rw [h.deriv,(h.smul_const v).deriv]

/-- Differentiating in the observation point twice preserves continuity
in the integration variable. The frame and the data need only
be continuous in this variable. -/
theorem frozen_second_continuous (A : E → E ≃L[ℝ] E)
    (hac : Continuous (fun x => (A x).toContinuousLinearMap)) {s : ℝ} (hs : 0 < s)
    {g : E → F} (hg : Continuous g) (x : E) :
    Continuous (fun y => fderiv ℝ (fderiv ℝ (fun z => frozen A s z y • g y)) x) := by
  have hk : ContDiff ℝ ∞ (kernel (E := E) s) :=
    contDiff_iff_contDiffAt.mpr fun z =>
      (kernel_smooth hs z).comp (f := fun q => (q,s)) z (contDiffAt_id.prodMk contDiffAt_const)
  have hd := ((hk.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous
  have hL := inverseFrame_continuous A hac
  have hr : Continuous (fun y => (A y).symm (x-y)) :=
    hL.clm_apply (continuous_const.sub continuous_id)
  refine continuous_clm_apply.mpr fun u => ?_
  refine continuous_clm_apply.mpr fun v => ?_
  simp_rw [frozen_second_smul A hs,ContinuousLinearMap.comp_apply]
  change Continuous (fun y => fderiv ℝ (fderiv ℝ (fun z => frozen A s z y)) x u v • g y)
  simp_rw [frozen_hessian A hs]
  exact ((weight_continuous A hac).mul (((hd.comp hr).clm_apply
    (hL.clm_apply continuous_const)).clm_apply (hL.clm_apply continuous_const))).smul hg

theorem frozen_time_continuous (A : E → E ≃L[ℝ] E)
    (hac : Continuous (fun x => (A x).toContinuousLinearMap)) {s : ℝ} (hs : 0 < s)
    {g : E → F} (hg : Continuous g) (x : E) :
    Continuous (fun y => deriv (fun a => frozen A a x y • g y) s) := by
  let e := stdOrthonormalBasis ℝ E
  have hk : ContDiff ℝ ∞ (kernel (E := E) s) :=
    contDiff_iff_contDiffAt.mpr fun z =>
      (kernel_smooth hs z).comp (f := fun q => (q,s)) z (contDiffAt_id.prodMk contDiffAt_const)
  have hd := ((hk.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous
  have hr : Continuous (fun y => (A y).symm (x-y)) :=
    (inverseFrame_continuous A hac).clm_apply (continuous_const.sub continuous_id)
  simp_rw [frozen_time_smul A hs,fun y => (frozen_time e A hs x y).deriv]
  refine ((weight_continuous A hac).mul ?_).smul hg
  exact continuous_finsetSum _ fun i _ =>
    ((hd.comp hr).clm_apply continuous_const).clm_apply continuous_const

private lemma hessian_le (A : E → E ≃L[ℝ] E) {s : ℝ} (hs : 0 < s) (x y : E) (v : F)
    {H M : ℝ} (h : ‖fderiv ℝ (fderiv ℝ (fun z => frozen A s z y)) x‖ ≤ H)
    (hv : ‖v‖ ≤ M) :
    ‖fderiv ℝ (fderiv ℝ (fun z => frozen A s z y • v)) x‖ ≤ H * M := by
  let S := (ContinuousLinearMap.smulRightL ℝ E F).flip v
  have hS : ‖S‖ ≤ M := by
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hv)
    intro z
    change ‖z.smulRight v‖ ≤ M * ‖z‖
    rw [ContinuousLinearMap.norm_smulRight_apply,mul_comm M]
    exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  rw [frozen_second_smul A hs,mul_comm H]
  exact (S.opNorm_comp_le _).trans (mul_le_mul hS h (norm_nonneg _) ((norm_nonneg _).trans hv))

variable [MeasurableSpace E] [BorelSpace E]
    (A : E → E ≃L[ℝ] E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hac : Continuous (fun x => (A x).toContinuousLinearMap))
    {s : ℝ} (hs : 0 < s) {g : E → F} (hg : Continuous g)
    {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) (x : E)

include hL ha hi hac hs hg hM

private theorem space_first_integrable :
    Integrable (fun y => fderiv ℝ (fun z => frozen A s z y • g y) x) := by
  obtain ⟨D,hD,hd⟩ := frozen_gradient_bound A hL ha hi
  have hd' : Continuous (fun y : E => fderiv ℝ (fun z => frozen A s z y) x) :=
    continuous_iff_continuousAt.mpr fun y =>
      (frozen_gradient_continuous A hac hs x y).comp (f := fun z => (s,x,z))
        (continuousAt_const.prodMk_nhds (continuousAt_const.prodMk_nhds continuousAt_id))
  have hm : Continuous (fun y : E =>
      (fderiv ℝ (fun z => frozen A s z y) x).smulRight (g y)) :=
    ((ContinuousLinearMap.smulRightL ℝ E F).continuous.comp hd').clm_apply hg
  have he (y : E) := fderiv_smul_const ((space_smooth A hs y).differentiable (by simp) x) (g y)
  simp_rw [he]
  have h := (majorant_integral (E := E) (zero_lt_one.trans_le hL) hs).1.comp_sub_left x
  refine ((h.const_mul D).mul_const M).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_mul (hd hs x y) (hM y) (norm_nonneg _) (mul_nonneg hD (majorant_nonneg _ hs _))

theorem frozen_spatial_second_integrable :
    Integrable (fun y => fderiv ℝ (fderiv ℝ (fun z => frozen A s z y • g y)) x) := by
  obtain ⟨H,hH,h⟩ := frozen_interior_bound A hL ha hi hs x
  exact (hH.mul_const M).mono' (frozen_second_continuous A hac hs hg x).aestronglyMeasurable
    (Eventually.of_forall fun y => hessian_le A hs x y (g y)
      (h y x (Metric.mem_ball_self zero_lt_one) s (by linarith) (by linarith)).1 (hM y))

/-- At a strictly positive time the frozen convolution admits its second
spatial derivative, with continuous bounded source. -/
theorem frozen_spatial_second :
    HasFDerivAt (fun r => fderiv ℝ (fun w => ∫ y, frozen A s w y • g y) r)
      (∫ y, fderiv ℝ (fderiv ℝ (fun z => frozen A s z y • g y)) x) x := by
  obtain ⟨H,hH,h⟩ := frozen_interior_bound A hL ha hi hs x
  have he (r : E) : fderiv ℝ (fun w => ∫ y, frozen A s w y • g y) r =
      (∫ y, fderiv ℝ (fun z => frozen A s z y • g y) r) := by
    rw [(frozen_spatial_deriv A hL ha hi hac hs hg hM r).fderiv]
    exact integral_congr_ae (Eventually.of_forall fun y =>
      (fderiv_smul_const ((space_smooth A hs y).differentiable (by simp) r) (g y)).symm)
  simp_rw [he]
  have hI := space_first_integrable A hL ha hi hac hs hg hM
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun r y => fderiv ℝ (fun z => frozen A s z y • g y) r)
    (F' := fun r y => fderiv ℝ (fderiv ℝ (fun z => frozen A s z y • g y)) r)
    (bound := fun y => H y * M) (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun r => (hI r).aestronglyMeasurable) (hI x)
    (frozen_second_continuous A hac hs hg x).aestronglyMeasurable ?_ (hH.mul_const M) ?_
  · filter_upwards with y
    exact fun r hr => hessian_le A hs r y (g y)
      (h y r hr s (by linarith) (by linarith)).1 (hM y)
  · filter_upwards with y
    intro r _
    have hh : ContDiff ℝ ∞ (fun z => frozen A s z y • g y) :=
      (space_smooth A hs y).smul contDiff_const
    exact ((hh.fderiv_right (m := ∞) (by simp)).differentiable (by simp) r).hasFDerivAt

private theorem time_deriv_and_integrable :
    Integrable (fun y => deriv (fun a => frozen A a x y • g y) s) ∧
    HasDerivAt (fun a => ∫ y, frozen A a x y • g y)
      (∫ y, deriv (fun a => frozen A a x y • g y) s) s := by
  obtain ⟨H,hH,h⟩ := frozen_interior_bound A hL ha hi hs x
  have hf {t : ℝ} (ht : t ∈ Icc (s/2) (2*s)) : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a y => frozen A a x y • g y)
    (F' := fun t y => deriv (fun a => frozen A a x y • g y) t)
    (bound := fun y => H y * M)
    (Icc_mem_nhds (show s/2 < s by linarith) (show s < 2*s by linarith)) ?_
    (frozen_spatial_integrable A hL ha hi hac hs hg hM x)
    (frozen_time_continuous A hac hs hg x).aestronglyMeasurable ?_ (hH.mul_const M) ?_
  · filter_upwards [lt_mem_nhds hs] with t ht
    exact (frozen_spatial_integrable A hL ha hi hac ht hg hM x).aestronglyMeasurable
  · filter_upwards with y
    intro t ht
    have he := (h y x (Metric.mem_ball_self zero_lt_one) t ht.1 ht.2).2
    rw [frozen_time_smul A (hf ht),norm_smul,Real.norm_eq_abs]
    exact mul_le_mul he (hM y) (norm_nonneg _) ((abs_nonneg _).trans he)
  · filter_upwards with y
    intro t ht
    exact ((frozen_time (stdOrthonormalBasis ℝ E) A (hf ht) x y).smul_const
      (g y)).differentiableAt.hasDerivAt

theorem frozen_spatial_time_integrable :
    Integrable (fun y => deriv (fun a => frozen A a x y • g y) s) :=
  (time_deriv_and_integrable A hL ha hi hac hs hg hM x).1

theorem frozen_spatial_time :
    HasDerivAt (fun a => ∫ y, frozen A a x y • g y)
      (∫ y, deriv (fun a => frozen A a x y • g y) s) s :=
  (time_deriv_and_integrable A hL ha hi hac hs hg hM x).2

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
