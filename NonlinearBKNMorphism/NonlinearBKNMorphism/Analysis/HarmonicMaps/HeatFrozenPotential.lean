import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrozenSpatial
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatVolterraEnvelope
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatVolterraIntegral

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Spatial derivative at the observation point, keeping the frame frozen at y. -/
def frozenGradient (A : E → E ≃L[ℝ] E) (s : ℝ) (x y : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun z => frozen A s z y) x

variable [MeasurableSpace E] [BorelSpace E]

/-- Differentiate a single positive lag after changing the integration
variable back to the original source point. This avoids differentiating u. -/
private theorem frozen_lag_deriv (A : E → E ≃L[ℝ] E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hac : Continuous (fun x => (A x).toContinuousLinearMap))
    {u : ℝ × E → F} (hu : Continuous u) {M : ℝ} (hM : ∀ p, ‖u p‖ ≤ M)
    (t : ℝ) {s : ℝ} (hs : 0 < s) (x : E) :
    HasFDerivAt (fun r => if s < t then
      (∫ z : E, frozen A s r (r-z) • u (t-s,r-z)) else 0)
      (if s < t then (∫ z : E, (frozenGradient A s x (x-z)).smulRight (u (t-s,x-z)))
      else 0) x := by
  by_cases h : s < t
  · simp only [h,ite_true]
    let g : E → F := fun y => u (t-s,y)
    have hg : Continuous g := hu.comp (continuous_const.prodMk continuous_id)
    have he (r : E) :
        (∫ z : E, frozen A s r (r-z) • u (t-s,r-z)) = ∫ y, frozen A s r y • g y :=
      integral_sub_left_eq_self (fun y => frozen A s r y • g y) volume r
    have hd :
        (∫ z : E, (frozenGradient A s x (x-z)).smulRight (u (t-s,x-z))) =
          ∫ y, (frozenGradient A s x y).smulRight (g y) :=
      integral_sub_left_eq_self (fun y => (frozenGradient A s x y).smulRight (g y)) volume x
    simp_rw [he,hd]
    exact frozen_spatial_deriv A hL ha hi hac hs hg (fun _ => hM _) x
  · simp only [h,ite_false]
    exact hasFDerivAt_const _ _

/-- The causal frozen potential has a spatial derivative for every time,
including the switch-on time. Its derivative is the Volterra convolution
with the gradient of the frozen kernel. The positive-lag estimate is
integrable at zero and independent of the observation point. -/
theorem frozen_potential_deriv (A : E → E ≃L[ℝ] E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hac : Continuous (fun x => (A x).toContinuousLinearMap))
    {T : ℝ} (hT : 0 < T) {u : ℝ × E → F} (hu : Continuous u)
    {M : ℝ} (hM : ∀ p, ‖u p‖ ≤ M) (t : ℝ) (x : E) :
    HasFDerivAt (fun r => volterra (frozen A) T u (t,r))
      (volterraB (ContinuousLinearMap.smulRightL ℝ E F) (frozenGradient A) T u (t,x)) x := by
  have hpos := zero_lt_one.trans_le hL
  obtain ⟨C,_,hc⟩ := frozen_bound A hL ha hi
  obtain ⟨D,hD,hd⟩ := frozen_gradient_bound A hL ha hi
  let K : ℝ → E → ℝ := fun s z => C * kernel (L^2*s) z
  let H : ℝ → E → ℝ := fun s z => D * majorant L s z
  have hK := gaussianEnvelope (E := E) (D := C) hpos
  obtain ⟨_,_,hH⟩ := majorantEnvelope (E := E) hpos hD
  have hk {s : ℝ} (hs : 0 < s) (r z : E) : |frozen A s r (r-z)| ≤ K s z := by
    simpa only [K,sub_sub_cancel] using hc hs r (r-z)
  have hh {s : ℝ} (hs : 0 < s) (r z : E) : ‖frozenGradient A s r (r-z)‖ ≤ H s z := by
    simpa only [H,frozenGradient,sub_sub_cancel] using hd hs r (r-z)
  let B := ContinuousLinearMap.smulRightL ℝ E F
  have hB (a : E →L[ℝ] ℝ) (b : F) : ‖B a b‖ ≤ ‖a‖ * ‖b‖ :=
    (ContinuousLinearMap.norm_smulRight_apply a b).le
  have hI (r : E) := volterra_time_integrable (frozen A) T K
    (fun hs => frozen_continuous A hac hs) (hK.2 hT).1 hK.1 hk hu hM (t,r)
  have hJ := volterraB_time_integrable B hB (frozenGradient A) T H
    (fun hs => frozen_gradient_continuous A hac hs) (hH.2 hT).1 hH.1 hh hu hM (t,x)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (Ioo 0 T))
    (F := fun r s => if s < t then (∫ z : E, frozen A s r (r-z) • u (t-s,r-z)) else 0)
    (F' := fun r s => if s < t then
      (∫ z : E, B (frozenGradient A s r (r-z)) (u (t-s,r-z))) else 0)
    (bound := fun s => (∫ z, H s z) * M) (s := univ) univ_mem
    (Eventually.of_forall fun r => (hI r).aestronglyMeasurable)
    (hI x) hJ.aestronglyMeasurable ?_ ((hH.2 hT).1.integrable.mul_const M) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact fun r _ => volterraB_lag_bound B hB (frozenGradient A) H hH.1 hh hM (t,r) hs.1
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact fun r _ => frozen_lag_deriv A hL ha hi hac hu hM t hs.1 r

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
