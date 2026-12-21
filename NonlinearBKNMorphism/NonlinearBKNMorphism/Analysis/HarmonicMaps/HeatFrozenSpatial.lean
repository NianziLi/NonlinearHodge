import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrozenGradient
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem spatial_majorant_nonneg {s : ℝ} (hs : 0 < s) (L : ℝ) (z : E) :
    0 ≤ majorant L s z :=
  mul_nonneg (by positivity) (kernel_nonneg _ _)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem majorant_far {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (u v : E)
    (hu : ‖u‖ ≤ 2 * ‖v‖) (hv : ‖v‖ ≤ 2 * ‖u‖) :
    majorant L s u ≤ (8 * 2 ^ Module.finrank ℝ E) * majorant (2 * L) s v := by
  have hk := kernel_dilate (by norm_num : (1:ℝ) ≤ 2) (show 0 < L ^ 2 * s by positivity) u v hv
  rw [← mul_assoc, ← mul_pow] at hk
  have hp : ‖u‖^3 / s^2 + ‖u‖ / s ≤ 8 * (‖v‖^3 / s^2 + ‖v‖ / s) := by
    calc
      _ ≤ (2 * ‖v‖)^3 / s^2 + (2 * ‖v‖) / s := by gcongr
      _ = 8 * (‖v‖^3 / s^2) + 2 * (‖v‖ / s) := by ring
      _ ≤ _ := by rw [mul_add]; gcongr; norm_num
  exact (mul_le_mul hp hk (kernel_nonneg _ _) (by positivity)).trans_eq
    (by unfold majorant; ring)

/-- A translated Gaussian majorant, independent of the center within
a unit ball. A compact cutoff absorbs the region near the pole. -/
theorem majorant_near_center {L s : ℝ} (hL : 0 < L) (hs : 0 < s) (x : E) :
    ∃ f : E → ℝ, Integrable f ∧
      ∀ y r : E, r ∈ Metric.ball x 1 → majorant L s (r-y) ≤ f y := by
  let C := Metric.closedBall (0:E) 3
  let U := Metric.closedBall x 2
  have hc : Continuous (majorant L s : E → ℝ) := by
    unfold majorant kernel
    fun_prop
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:E) 3).exists_bound_of_continuousOn hc.continuousOn
  let h := U.indicator (fun _ : E => K)
  let k := fun y : E => (8 * 2 ^ Module.finrank ℝ E) * majorant (2 * L) s (x-y)
  have hi : Integrable h := by
    have hh : IntegrableOn (fun _ : E => K) U :=
      continuousOn_const.integrableOn_compact (isCompact_closedBall x 2)
    exact hh.integrable_indicator Metric.isClosed_closedBall.measurableSet
  have hk : Integrable k :=
    ((majorant_integral (E := E) (show 0 < 2*L by positivity) hs).1.comp_sub_left x).const_mul _
  refine ⟨fun y => h y + k y, hi.add hk, ?_⟩
  intro y r hr
  change majorant L s (r-y) ≤ h y + k y
  have hd : ‖r-x‖ < 1 := by simpa [Metric.mem_ball,dist_eq_norm] using hr
  have hd' : ‖x-r‖ < 1 := by rw [norm_sub_rev]; exact hd
  by_cases hy : y ∈ U
  · have hxy : ‖x-y‖ ≤ 2 := by
      rw [norm_sub_rev]
      simpa [U,Metric.mem_closedBall,dist_eq_norm] using hy
    have h₃ : r-y ∈ C := by
      unfold C
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (norm_sub_le_norm_sub_add_norm_sub r x y).trans (by linarith)
    have hh : h y = K := Set.indicator_of_mem hy _
    have hn : 0 ≤ k y := mul_nonneg (by positivity) (spatial_majorant_nonneg hs _ _)
    rw [hh]
    exact (le_abs_self _).trans ((hK _ h₃).trans (le_add_of_nonneg_right hn))
  · have hxy : 2 < ‖x-y‖ := by
      rw [norm_sub_rev]
      simpa [U,Metric.mem_closedBall,dist_eq_norm] using hy
    have hh : h y = 0 := Set.indicator_of_notMem hy _
    rw [hh,zero_add]
    refine majorant_far hs hL _ _ ?_ ?_
    · linarith [norm_sub_le_norm_sub_add_norm_sub r x y]
    · linarith [norm_sub_le_norm_sub_add_norm_sub x r y]

omit [FiniteDimensional ℝ F] in
theorem frozen_spatial_integrable (A : E → E ≃L[ℝ] E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hac : Continuous (fun x => (A x).toContinuousLinearMap))
    {s : ℝ} (hs : 0 < s) {g : E → F} (hg : Continuous g)
    {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) (x : E) :
    Integrable (fun y => frozen A s x y • g y) := by
  obtain ⟨K,hK,hw⟩ := frozen_bound A hL ha hi
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hk := (kernel_integrable (E := E) (show 0 < L^2 * s by positivity)).comp_sub_left x
  have hc : Continuous (fun y => frozen A s x y) :=
    continuous_iff_continuousAt.mpr fun y =>
      (frozen_continuous A hac hs x y).comp (f := fun z => (s,x,z))
        (continuousAt_const.prodMk_nhds (continuousAt_const.prodMk_nhds continuousAt_id))
  refine (hk.const_mul (K * M)).mono'
    (hc.smul hg).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul (hw hs x y) (hM y) (norm_nonneg _)
    (mul_nonneg hK (kernel_nonneg _ _))).trans_eq (by ring)

omit [FiniteDimensional ℝ F] in
/-- Differentiation under the spatial integral for continuous, bounded data.
The majorant is locally uniform in the observation point. -/
theorem frozen_spatial_deriv (A : E → E ≃L[ℝ] E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hac : Continuous (fun x => (A x).toContinuousLinearMap))
    {s : ℝ} (hs : 0 < s) {g : E → F} (hg : Continuous g)
    {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) (x : E) :
    HasFDerivAt (fun r => ∫ y, frozen A s r y • g y)
      (∫ y, (fderiv ℝ (fun z => frozen A s z y) x).smulRight (g y)) x := by
  obtain ⟨D,hD,hd⟩ := frozen_gradient_bound A hL ha hi
  obtain ⟨f,hf,hb⟩ := majorant_near_center (zero_lt_one.trans_le hL) hs x
  have h₀ := frozen_spatial_integrable A hL ha hi hac hs hg hM
  have hd' : Continuous (fun y : E => fderiv ℝ (fun z => frozen A s z y) x) :=
    continuous_iff_continuousAt.mpr fun y =>
      (frozen_gradient_continuous A hac hs x y).comp (f := fun z => (s,x,z))
        (continuousAt_const.prodMk_nhds (continuousAt_const.prodMk_nhds continuousAt_id))
  have hm : Continuous (fun y : E =>
      (fderiv ℝ (fun z => frozen A s z y) x).smulRight (g y)) :=
    ((ContinuousLinearMap.smulRightL ℝ E F).continuous.comp hd').clm_apply hg
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun r y => frozen A s r y • g y)
    (F' := fun r y => (fderiv ℝ (fun z => frozen A s z y) r).smulRight (g y))
    (bound := fun y => D * f y * M) (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun r => (h₀ r).aestronglyMeasurable)
    (h₀ x) hm.aestronglyMeasurable ?_ ((hf.const_mul D).mul_const M) ?_
  · filter_upwards with y
    intro r hr
    have e := (hd hs r y).trans (mul_le_mul_of_nonneg_left (hb y r hr) hD)
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul e (hM y) (norm_nonneg _) ((norm_nonneg _).trans e)
  · filter_upwards with y
    intro r _
    have hc : ContDiffAt ℝ ∞ (fun z => frozen A s z y) r :=
      (frozen_smooth A hs r y).comp (f := fun z => (z,s)) r
        (contDiffAt_id.prodMk contDiffAt_const)
    exact (hc.differentiableAt (by simp)).hasFDerivAt.smul_const (g y)

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
