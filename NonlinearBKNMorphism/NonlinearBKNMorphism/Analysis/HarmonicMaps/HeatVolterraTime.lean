import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


/-- Exchange the order on an open triangle, allowing an integrable
singularity in the inner variable at zero. -/
private theorem triangle_exchange (G : ℝ → ℝ → F) (T : ℝ)
    (hc : ContinuousOn (Function.uncurry G) (Ioo 0 T ×ˢ Ioo 0 T))
    (B : ℝ → ℝ) (hB : IntegrableOn B (Ioo 0 T))
    (hb : ∀ w s, 0 < s → ‖G w s‖ ≤ B s) :
    IntegrableOn (fun w => ∫ s in Ioo 0 w, G w s) (Ioo 0 T) ∧
    (∫ w in Ioo 0 T, ∫ s in Ioo 0 w, G w s) =
    ∫ s in Ioo 0 T, ∫ w in Ioo s T, G w s := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let H := fun w s : ℝ => (Iio w).indicator (G w) s
  have hG : Integrable (Function.uncurry G) (μ.prod μ) := by
    have hI : Integrable B μ := hB
    refine (hI.comp_snd μ).mono' ?_ ?_
    · unfold μ
      rw [Measure.prod_restrict]
      exact hc.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
    · unfold μ
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
      exact hb p.1 p.2 hp.2.1
  have hH : Integrable (Function.uncurry H) (μ.prod μ) :=
    hG.indicator (show MeasurableSet {p : ℝ × ℝ | p.2 < p.1} from
      measurableSet_lt measurable_snd measurable_fst)
  have hleft : (fun w => ∫ s, H w s ∂μ) =ᵐ[μ] (fun w => ∫ s in Ioo 0 w, G w s) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 T) measurableSet_Ioo] with w hw
    unfold H μ
    rw [setIntegral_indicator measurableSet_Iio]
    have he : Ioo 0 T ∩ Iio w = Ioo 0 w := by
      ext s
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans hw.2⟩,h.2⟩⟩
    rw [he]
  have hright : (fun s => ∫ w, H w s ∂μ) =ᵐ[μ] (fun s => ∫ w in Ioo s T, G w s) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 T) measurableSet_Ioo] with s hs
    have he : Ioo 0 T ∩ Ioi s = Ioo s T := by
      ext w
      exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hs.1.trans h.1,h.2⟩,h.1⟩⟩
    change (∫ w in Ioo 0 T, (Ioi s).indicator (fun w => G w s) w) = _
    rw [setIntegral_indicator measurableSet_Ioi,he]
  exact ⟨hH.integral_prod_left.congr hleft, (integral_congr_ae hleft).symm.trans
    ((integral_integral_swap (f := H) hH).trans (integral_congr_ae hright))⟩

/-- A Volterra integral with a locally integrable majorant in the lag
is continuous, including at the initial time. -/
theorem volterra_source_continuous (D : ℝ → ℝ → F)
    (hD : ∀ s : ℝ, 0 < s → ∀ r, ContinuousAt (fun p : ℝ × ℝ => D p.1 p.2) (s,r))
    (B : ℝ → ℝ) (hB : ∀ T : ℝ, 0 < T → IntegrableOn B (Ioo 0 T))
    (hb : ∀ s : ℝ, 0 < s → ∀ r, ‖D s r‖ ≤ B s) :
    Continuous (fun t => ∫ s in Ioo 0 t, D s (t-s)) := by
  rw [continuous_iff_continuousAt]
  intro t
  let T := max 0 t + 1
  have ht : t < T := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have hT : 0 < T := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let H := fun (w : ℝ) => (Iio w).indicator (fun s => D s (w-s))
  have hm : ∀ᶠ w in 𝓝 t, AEStronglyMeasurable (H w) μ := by
    refine Eventually.of_forall fun w => ?_
    have hc : ContinuousOn (fun s => D s (w-s)) (Ioo 0 T) := by
      refine continuousOn_of_forall_continuousAt fun s hs => ?_
      exact (hD s hs.1 (w-s)).comp (f := fun s => (s,w-s))
        (continuousAt_id.prodMk (continuousAt_const.sub continuousAt_id))
    exact (hc.aestronglyMeasurable measurableSet_Ioo).indicator measurableSet_Iio
  have hbound : ∀ᶠ w in 𝓝 t, ∀ᵐ s ∂μ, ‖H w s‖ ≤ B s := by
    refine Eventually.of_forall fun w => ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 T) measurableSet_Ioo] with s hs
    have h := hb s hs.1 (w-s)
    by_cases h' : s ∈ Iio w
    · simpa only [H,indicator_of_mem h'] using h
    · simpa only [H,indicator_of_notMem h',norm_zero] using (norm_nonneg _).trans h
  have hconv : ∀ᵐ s ∂μ, Tendsto (fun w => H w s) (𝓝 t) (𝓝 (H t s)) := by
    have hne : ∀ᵐ s ∂μ, s ≠ t := by rw [ae_iff]; simp
    filter_upwards [hne,ae_restrict_mem (μ := volume) (s := Ioo 0 T) measurableSet_Ioo]
      with s hst hs
    rcases hst.lt_or_gt with h|h
    · have hd : ContinuousAt (fun w => D s (w-s)) t :=
        (hD s hs.1 (t-s)).comp (f := fun w => (s,w-s))
          (continuousAt_const.prodMk (continuousAt_id.sub continuousAt_const))
      rw [show H t s = D s (t-s) from indicator_of_mem (show s ∈ Iio t from h) _]
      refine hd.tendsto.congr' ?_
      filter_upwards [Ioi_mem_nhds h] with w hw
      exact (indicator_of_mem (show s ∈ Iio w from hw) (fun s => D s (w-s))).symm
    · rw [show H t s = 0 from indicator_of_notMem (show s ∉ Iio t from not_lt.mpr h.le) _]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Iio_mem_nhds h] with w hw
      exact (indicator_of_notMem (show s ∉ Iio w from not_lt.mpr (le_of_lt (show w < s from hw))) (fun s => D s (w-s))).symm
  have he (w : ℝ) (hw : w < T) :
      (∫ s, H w s ∂μ) = ∫ s in Ioo 0 w, D s (w-s) := by
    unfold H μ
    rw [setIntegral_indicator measurableSet_Iio]
    have hh : Ioo 0 T ∩ Iio w = Ioo 0 w := by
      ext s
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans hw⟩,h.2⟩⟩
    rw [hh]
  have h := tendsto_integral_filter_of_dominated_convergence B hm hbound (hB T hT) hconv
  rw [he t ht] at h
  refine h.congr' ?_
  filter_upwards [Iio_mem_nhds ht] with w hw
  exact he w hw


omit [NormedSpace ℝ F] in
theorem volterra_source_integrable (D : ℝ → ℝ → F)
    (hD : ∀ s : ℝ, 0 < s → ∀ r, ContinuousAt (fun p : ℝ × ℝ => D p.1 p.2) (s,r))
    (B : ℝ → ℝ) (hB : ∀ T : ℝ, 0 < T → IntegrableOn B (Ioo 0 T))
    (hb : ∀ s : ℝ, 0 < s → ∀ r, ‖D s r‖ ≤ B s) (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun s => D s (t-s)) (Ioo 0 t) := by
  have hc : ContinuousOn (fun s => D s (t-s)) (Ioo 0 t) := by
    refine continuousOn_of_forall_continuousAt fun s hs => ?_
    exact (hD s hs.1 (t-s)).comp (f := fun s => (s,t-s))
      (continuousAt_id.prodMk (continuousAt_const.sub continuousAt_id))
  apply Integrable.mono' (hB t ht) (hc.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact hb s hs.1 _

variable [CompleteSpace F]

/-- Differentiation of a Volterra convolution in the lag. The source-time
argument requires no differentiability. -/
theorem volterra_time_derivative_of_slices (K D : ℝ → ℝ → F)
    (hK : ∀ r, ContinuousOn (fun s => K s r) (Ici 0)) (hK0 : Continuous (K 0))
    (hD : ∀ s : ℝ, 0 < s → ∀ r, ContinuousAt (fun p : ℝ × ℝ => D p.1 p.2) (s,r))
    (hd : ∀ s : ℝ, 0 < s → ∀ r, HasDerivAt (fun a => K a r) (D s r) s)
    (B : ℝ → ℝ) (hB : ∀ T : ℝ, 0 < T → IntegrableOn B (Ioo 0 T))
    (hb : ∀ s : ℝ, 0 < s → ∀ r, ‖D s r‖ ≤ B s) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun u => ∫ s in Ioo 0 u, K s (u-s))
      (K 0 t + ∫ s in Ioo 0 t, D s (t-s)) t := by
  let V := fun w => K 0 w + ∫ s in Ioo 0 w, D s (w-s)
  have hV : Continuous V := hK0.add (volterra_source_continuous D hD B hB hb)
  have hv : HasDerivAt (fun u => ∫ w in (0:ℝ)..u, V w) (V t) t :=
    intervalIntegral.integral_hasDerivAt_right (hV.intervalIntegrable _ _)
      (hV.stronglyMeasurable.stronglyMeasurableAtFilter) hV.continuousAt
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with u hu
  have hu' : 0 < u := hu
  have htime (w : ℝ) (hw : 0 < w) (r : ℝ) :
      K w r = K 0 r + ∫ s in Ioo 0 w, D s r := by
    have hc : ContinuousOn (fun s => D s r) (Ioo 0 w) := by
      refine continuousOn_of_forall_continuousAt fun s hs => ?_
      exact (hD s hs.1 r).comp (f := fun s => (s,r))
        (continuousAt_id.prodMk continuousAt_const)
    have hi : IntegrableOn (fun s => D s r) (Ioo 0 w) := by
      apply Integrable.mono' (hB w hw) (hc.aestronglyMeasurable measurableSet_Ioo)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hb s hs.1 _
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun s => K s r) (f' := fun s => D s r) hw.le
      ((hK r).mono (fun _ h => h.1)) (fun s hs => hd s hs.1 r)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hw.le).2 hi)
    rw [intervalIntegral.integral_of_le hw.le,integral_Ioc_eq_integral_Ioo] at h
    rw [h,add_sub_cancel]
  have hc1 : ContinuousOn (Function.uncurry (fun w s => D s (u-w)))
      (Ioo 0 u ×ˢ Ioo 0 u) := by
    refine continuousOn_of_forall_continuousAt fun q hq => ?_
    exact (hD q.2 hq.2.1 (u-q.1)).comp (f := fun q : ℝ × ℝ => (q.2,u-q.1))
      (continuousAt_snd.prodMk (continuousAt_const.sub continuousAt_fst))
  have hc2 : ContinuousOn (Function.uncurry (fun w s => D s (w-s)))
      (Ioo 0 u ×ˢ Ioo 0 u) := by
    refine continuousOn_of_forall_continuousAt fun q hq => ?_
    exact (hD q.2 hq.2.1 (q.1-q.2)).comp (f := fun q : ℝ × ℝ => (q.2,q.1-q.2))
      (continuousAt_snd.prodMk (continuousAt_fst.sub continuousAt_snd))
  obtain ⟨hi1,he1⟩ := triangle_exchange _ u hc1 B (hB u hu') (fun _ s hs => hb s hs _)
  obtain ⟨hi2,he2⟩ := triangle_exchange _ u hc2 B (hB u hu') (fun _ s hs => hb s hs _)
  have hk1 : Continuous (fun w => K 0 (u-w)) :=
    hK0.comp (continuous_const.sub continuous_id)
  have h0 : (∫ w in Ioo 0 u, K 0 (u-w)) = ∫ w in Ioo 0 u, K 0 w := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := u) (K 0) u
    simpa only [sub_self,sub_zero,intervalIntegral.integral_of_le hu'.le,
      integral_Ioc_eq_integral_Ioo] using h
  rw [intervalIntegral.integral_of_le hu'.le,integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ w in Ioo 0 u, (K 0 (u-w) + ∫ s in Ioo 0 w, D s (u-w)) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro w hw
      exact htime w hw.1 _
    _ = ∫ w in Ioo 0 u, V w := by
      unfold V
      rw [integral_add (hk1.integrableOn_Icc.mono_set Ioo_subset_Icc_self) hi1,
        integral_add (hK0.integrableOn_Icc.mono_set Ioo_subset_Icc_self) hi2,
        h0,he1,he2]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      have h₁ := intervalIntegral.integral_comp_sub_left (a := s) (b := u) (D s) u
      have h₂ := intervalIntegral.integral_comp_sub_right (a := s) (b := u) (D s) s
      rw [sub_self] at h₁ h₂
      have hh := h₁.trans h₂.symm
      rw [intervalIntegral.integral_of_le hs.2.le, intervalIntegral.integral_of_le hs.2.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hh
      exact hh

theorem volterra_time_derivative (K D : ℝ → ℝ → F)
    (hK : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Ici 0 ×ˢ univ))
    (hD : ∀ s : ℝ, 0 < s → ∀ r, ContinuousAt (fun p : ℝ × ℝ => D p.1 p.2) (s,r))
    (hd : ∀ s : ℝ, 0 < s → ∀ r, HasDerivAt (fun a => K a r) (D s r) s)
    (B : ℝ → ℝ) (hB : ∀ T : ℝ, 0 < T → IntegrableOn B (Ioo 0 T))
    (hb : ∀ s : ℝ, 0 < s → ∀ r, ‖D s r‖ ≤ B s) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun u => ∫ s in Ioo 0 u, K s (u-s))
      (K 0 t + ∫ s in Ioo 0 t, D s (t-s)) t := by
  have hs (r : ℝ) : ContinuousOn (fun s => K s r) (Ici 0) :=
    hK.comp (f := fun s => (s,r)) (continuous_id.prodMk continuous_const).continuousOn
      (fun _ h => ⟨h,mem_univ _⟩)
  have hh : Continuous (K 0) :=
    hK.comp_continuous (f := fun r => (0,r)) (continuous_const.prodMk continuous_id)
      (fun _ => ⟨show (0:ℝ) ≤ 0 from le_rfl,mem_univ _⟩)
  exact volterra_time_derivative_of_slices K D hs hh hD hd B hB hb t ht

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
