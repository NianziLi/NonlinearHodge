import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatGaussianParametrix
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Causal Volterra convolution, with the source extended by zero to
nonpositive times. The lag is truncated at T. -/
def volterra (R : ℝ → E → E → ℝ) (T : ℝ) (u : ℝ × E → F) (p : ℝ × E) : F :=
  ∫ s in Ioo 0 T, if s < p.1 then
    (∫ z : E, R s p.2 (p.2-z) • u (p.1-s,p.2-z)) else 0

section Bilinear

variable {G J : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    (B : G →L[ℝ] F →L[ℝ] J) (hB : ∀ a b, ‖B a b‖ ≤ ‖a‖ * ‖b‖)

/-- The same convolution with a bounded bilinear pairing. A vector-valued
kernel can for example encode a spatial derivative. -/
def volterraB (R : ℝ → E → E → G) (T : ℝ) (u : ℝ × E → F) (p : ℝ × E) : J :=
  ∫ s in Ioo 0 T, if s < p.1 then
    (∫ z : E, B (R s p.2 (p.2-z)) (u (p.1-s,p.2-z))) else 0

private def lag (R : ℝ → E → E → G) (u : ℝ × E → F) (p : ℝ × E) (s : ℝ) : J :=
  if s < p.1 then (∫ z : E, B (R s p.2 (p.2-z)) (u (p.1-s,p.2-z))) else 0

variable (R : ℝ → E → E → G) (T : ℝ) (H : ℝ → E → ℝ)
  (hR : ∀ {s : ℝ}, 0 < s → ∀ x y : E,
    ContinuousAt (fun p : ℝ × E × E => R p.1 p.2.1 p.2.2) (s,x,y))
  (hI : IntegrableOn (fun s => ∫ z, H s z) (Ioo 0 T))
  (hS : ∀ {s : ℝ}, 0 < s → Integrable (H s))
  (hb : ∀ {s : ℝ}, 0 < s → ∀ x z, ‖R s x (x-z)‖ ≤ H s z)
  {u v : ℝ × E → F} (hu : Continuous u) (hv : Continuous v)
  {M N : ℝ} (hM : ∀ p, ‖u p‖ ≤ M) (hN : ∀ p, ‖v p‖ ≤ N)

include hR hu in
private lemma lag_measurable (p : ℝ × E) :
    AEStronglyMeasurable (lag B R u p) (volume.restrict (Ioo 0 T)) := by
  let G := fun q : ℝ × E => B (R q.1 p.2 (p.2-q.2)) (u (p.1-q.1,p.2-q.2))
  have hc : ContinuousOn G (Ioo 0 T ×ˢ univ) := by
    intro q hq
    have hf : Continuous (fun w : ℝ × E => (w.1,p.2,p.2-w.2)) :=
      continuous_fst.prodMk (continuous_const.prodMk (continuous_const.sub continuous_snd))
    have hg : Continuous (fun w : ℝ × E => (p.1-w.1,p.2-w.2)) :=
      (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)
    exact ((B.continuous.continuousAt.comp ((hR hq.1.1 p.2 (p.2-q.2)).comp
      (f := fun w : ℝ × E => (w.1,p.2,p.2-w.2)) hf.continuousAt)).clm_apply
      (hu.comp hg).continuousAt).continuousWithinAt
  have hm : AEStronglyMeasurable G ((volume.restrict (Ioo 0 T)).prod volume) := by
    have he : (volume.restrict (Ioo 0 T)).prod (volume : Measure E) =
        (volume.prod volume).restrict (Ioo 0 T ×ˢ univ) := by
      simpa only [Measure.restrict_univ] using
        (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure E))
          (Ioo 0 T) univ)
    rw [he]
    exact hc.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  exact hm.integral_prod_right'.indicator (measurableSet_Iio (a := p.1))

include hB hb hM in
omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma spatial_majorant {s : ℝ} (hs : 0 < s) (p : ℝ × E) (z : E) :
    ‖B (R s p.2 (p.2-z)) (u (p.1-s,p.2-z))‖ ≤ H s z * M := by
  refine (hB _ _).trans ?_
  exact mul_le_mul (hb hs p.2 z) (hM _) (norm_nonneg _) ((norm_nonneg _).trans (hb hs p.2 z))

include hR hu in
omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma spatial_continuous {s : ℝ} (hs : 0 < s) (p : ℝ × E) :
    Continuous (fun z : E => B (R s p.2 (p.2-z)) (u (p.1-s,p.2-z))) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hf : Continuous (fun w : E => (s,p.2,p.2-w)) :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_const.sub continuous_id))
  exact (B.continuous.continuousAt.comp ((hR hs p.2 (p.2-z)).comp (f := fun w : E => (s,p.2,p.2-w)) hf.continuousAt)).clm_apply
    (hu.comp (continuous_const.prodMk (continuous_const.sub continuous_id))).continuousAt

include hB hR hS hb hu hM in
theorem volterraB_spatial_integrable {s : ℝ} (hs : 0 < s) (p : ℝ × E) :
    Integrable (fun z : E => B (R s p.2 (p.2-z)) (u (p.1-s,p.2-z))) :=
  ((hS hs).mul_const M).mono' (spatial_continuous B R hR hu hs p).aestronglyMeasurable
    (Eventually.of_forall (spatial_majorant B hB R H hb hM hs p))


include hB hS hb hM in
/-- Pointwise differentiation majorant before integrating in time. -/
theorem volterraB_lag_bound (p : ℝ × E) {s : ℝ} (hs : 0 < s) :
    ‖if s < p.1 then (∫ z : E, B (R s p.2 (p.2-z)) (u (p.1-s,p.2-z))) else 0‖ ≤
      (∫ z, H s z) * M := by
  have hm := spatial_majorant B hB R H hb hM hs p
  have h := norm_integral_le_of_norm_le ((hS hs).mul_const M) (Eventually.of_forall hm)
  rw [integral_mul_const] at h
  split
  · exact h
  · rw [norm_zero]
    exact (norm_nonneg _).trans h

include hB hS hb hM in
private lemma lag_majorant (p : ℝ × E) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 T), ‖lag B R u p s‖ ≤ (∫ z, H s z) * M := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact volterraB_lag_bound B hB R H hS hb hM p hs.1

include hB hR hI hS hb hu hM in
theorem volterraB_time_integrable (p : ℝ × E) :
    IntegrableOn (fun s => if s < p.1 then
      (∫ z : E, B (R s p.2 (p.2-z)) (u (p.1-s,p.2-z))) else 0) (Ioo 0 T) :=
  (hI.integrable.mul_const M).mono' (lag_measurable B R T hR hu p)
    (lag_majorant B hB R T H hS hb hM p)

include hB hR hS hb hu hM in
private lemma lag_continuous {s : ℝ} (hs : 0 < s) {p : ℝ × E} (hp : s ≠ p.1) :
    ContinuousAt (fun q => lag B R u q s) p := by
  rcases lt_or_gt_of_ne hp with h|h
  · have hc : Continuous (fun q : ℝ × E =>
        ∫ z : E, B (R s q.2 (q.2-z)) (u (q.1-s,q.2-z))) := by
      refine continuous_of_dominated
        (F := fun (q : ℝ × E) (z : E) => B (R s q.2 (q.2-z)) (u (q.1-s,q.2-z)))
        (fun q => (spatial_continuous B R hR hu hs q).aestronglyMeasurable)
        (fun q => Eventually.of_forall (spatial_majorant B hB R H hb hM hs q))
        ((hS hs).mul_const M) ?_
      apply Eventually.of_forall
      intro z
      rw [continuous_iff_continuousAt]
      intro q
      have hf : Continuous (fun w : ℝ × E => (s,w.2,w.2-z)) :=
        continuous_const.prodMk (continuous_snd.prodMk (continuous_snd.sub continuous_const))
      exact (B.continuous.continuousAt.comp ((hR hs q.2 (q.2-z)).comp (f := fun w : ℝ × E => (s,w.2,w.2-z))
        hf.continuousAt)).clm_apply (hu.comp ((continuous_fst.sub continuous_const).prodMk
          (continuous_snd.sub continuous_const))).continuousAt
    apply hc.continuousAt.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.tendsto (Ioi_mem_nhds h)] with q hq
    exact ite_eq_left hq
  · apply (continuousAt_const (y := (0:J))).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.tendsto (Iio_mem_nhds h)] with q hq
    exact ite_eq_right (not_lt.mpr (le_of_lt hq))

include hB hR hI hS hb hu hM in
/-- Continuity in the space-time variables follows by dominated convergence
first in space and then in time. At a fixed point the moving cutoff has
only one exceptional time, which is negligible. -/
theorem volterraB_bound :
    Continuous (volterraB B R T u) ∧
    ∀ p, ‖volterraB B R T u p‖ ≤ (∫ s in Ioo 0 T, ∫ z, H s z) * M := by
  have hi := hI.integrable.mul_const M
  have he := lag_majorant B hB R T H hS hb hM
  constructor
  · rw [continuous_iff_continuousAt]
    intro p
    refine continuousAt_of_dominated (F := lag B R u)
      (Eventually.of_forall (lag_measurable B R T hR hu))
      (Eventually.of_forall he) hi ?_
    have hn : ∀ᵐ s : ℝ, s ≠ p.1 := by
      rw [ae_iff]
      simp only [not_not]
      exact measure_singleton p.1
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hn] with s hs hne
    exact lag_continuous B hB R H hR hS hb hu hM hs.1 hne
  · intro p
    exact (norm_integral_le_of_norm_le hi (he p)).trans_eq (integral_mul_const _ _)

end Bilinear

variable (R : ℝ → E → E → ℝ) (T : ℝ) (H : ℝ → E → ℝ)
  (hR : ∀ {s : ℝ}, 0 < s → ∀ x y : E,
    ContinuousAt (fun p : ℝ × E × E => R p.1 p.2.1 p.2.2) (s,x,y))
  (hI : IntegrableOn (fun s => ∫ z, H s z) (Ioo 0 T))
  (hS : ∀ {s : ℝ}, 0 < s → Integrable (H s))
  (hb : ∀ {s : ℝ}, 0 < s → ∀ x z, |R s x (x-z)| ≤ H s z)
  {u v : ℝ × E → F} (hu : Continuous u) (hv : Continuous v)
  {M N : ℝ} (hM : ∀ p, ‖u p‖ ≤ M) (hN : ∀ p, ‖v p‖ ≤ N)

include hS hb hM in
theorem volterra_lag_bound (p : ℝ × E) {s : ℝ} (hs : 0 < s) :
    ‖if s < p.1 then (∫ z : E, R s p.2 (p.2-z) • u (p.1-s,p.2-z)) else 0‖ ≤
      (∫ z, H s z) * M :=
  volterraB_lag_bound (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun a b => (norm_smul a b).le) R H hS
    (fun hs x z => (Real.norm_eq_abs _).le.trans (hb hs x z)) hM p hs

include hR hS hb hu hM in
theorem volterra_spatial_integrable {s : ℝ} (hs : 0 < s) (p : ℝ × E) :
    Integrable (fun z : E => R s p.2 (p.2-z) • u (p.1-s,p.2-z)) :=
  volterraB_spatial_integrable (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun a b => (norm_smul a b).le) R H hR hS
    (fun hs x z => (Real.norm_eq_abs _).le.trans (hb hs x z)) hu hM hs p

include hR hI hS hb hu hM in
theorem volterra_time_integrable (p : ℝ × E) :
    IntegrableOn (fun s => if s < p.1 then
      (∫ z : E, R s p.2 (p.2-z) • u (p.1-s,p.2-z)) else 0) (Ioo 0 T) :=
  volterraB_time_integrable (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun a b => (norm_smul a b).le) R T H hR hI hS
    (fun hs x z => (Real.norm_eq_abs _).le.trans (hb hs x z)) hu hM p

include hR hI hS hb hu hM in
theorem volterra_bound :
    Continuous (volterra R T u) ∧
    ∀ p, ‖volterra R T u p‖ ≤ (∫ s in Ioo 0 T, ∫ z, H s z) * M := by
  exact volterraB_bound (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun a b => (norm_smul a b).le) R T H hR hI hS
    (fun hs x z => (Real.norm_eq_abs _).le.trans (hb hs x z)) hu hM

include hR hI hS hb hu hv hM hN in
theorem volterra_sub :
    volterra R T (u-v) = volterra R T u - volterra R T v := by
  funext p
  have hi := volterra_time_integrable R T H hR hI hS hb hu hM p
  have hj := volterra_time_integrable R T H hR hI hS hb hv hN p
  refine Eq.trans ?_ (integral_sub hi hj)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  by_cases hp : s < p.1
  · simp only [hp, ite_true, Pi.sub_apply, smul_sub]
    exact integral_sub (volterra_spatial_integrable R H hR hS hb hu hM hs.1 p)
      (volterra_spatial_integrable R H hR hS hb hv hN hs.1 p)
  · simp [hp]

/-- At nonpositive source time this convolution vanishes, even for
a source function whose trace at time zero is nonzero. -/
theorem volterra_zero {p : ℝ × E} (hp : p.1 ≤ 0) : volterra R T u p = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact ite_eq_right (not_lt.mpr (hp.trans hs.1.le))

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
