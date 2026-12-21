import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatLagContinuity
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatLagEquation
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatCorrectionEquation

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology NNReal
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι]


/-- The potential without a cutoff in the lag. -/
def frozenPotential (A : E → E ≃L[ℝ] E) (u : ℝ × E → F) (t : ℝ) (x : E) : F :=
  ∫ s in Ioo 0 t, lagValue A s (fun y => u (t-s,y)) x

omit [FiniteDimensional ℝ F] in
theorem frozenPotential_volterra (A : E → E ≃L[ℝ] E) (u : ℝ × E → F)
    {t T : ℝ} (ht : t ≤ T) (x : E) :
    frozenPotential A u t x = volterra (frozen A) T u (t,x) :=
  (volterra_eq (frozen A) T u ht x).symm

theorem sqrt_time_integrable {C : ℝ} (hC : 0 ≤ C) (T : ℝ) (hT : 0 < T) :
    IntegrableOn (fun s => C / Real.sqrt s) (Ioo 0 T) := by
  let G := fun s : ℝ => 2 * C * Real.sqrt s
  have hg : Continuous G := continuous_const.mul Real.continuous_sqrt
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg hg.continuousOn
  · rw [min_eq_left hT.le,max_eq_right hT.le]
    intro s hs
    have h : (2*C) * (1 / (2 * Real.sqrt s)) = C / Real.sqrt s := by
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [← h]
    exact (Real.hasDerivAt_sqrt hs.1.ne').const_mul _
  · exact fun s _ => div_nonneg hC (Real.sqrt_nonneg s)

omit [FiniteDimensional ℝ F] in
theorem potential_gradient_integral (A : E → E ≃L[ℝ] E)
    {L : ℝ} (hL : 1 ≤ L) (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hac : Continuous (fun x => (A x).toContinuousLinearMap)) {u : ℝ × E → F}
    (hu : Continuous u) {M : ℝ} (hM : ∀ p, ‖u p‖ ≤ M) {t : ℝ} (ht : 0 < t) (x : E) :
    IntegrableOn (fun s => fderiv ℝ (lagValue A s (fun y => u (t-s,y))) x) (Ioo 0 t) ∧
      HasFDerivAt (frozenPotential A u t)
        (∫ s in Ioo 0 t, fderiv ℝ (lagValue A s (fun y => u (t-s,y))) x) x := by
  obtain ⟨D,hD,hd⟩ := frozen_gradient_bound A hL ha hi
  let H : ℝ → E → ℝ := fun s z => D * majorant L s z
  obtain ⟨_,_,hH⟩ := majorantEnvelope (E:=E) (zero_lt_one.trans_le hL) hD
  have hh {s : ℝ} (hs : 0 < s) (r z : E) : ‖frozenGradient A s r (r-z)‖ ≤ H s z := by
    simpa only [H,frozenGradient,sub_sub_cancel] using hd hs r (r-z)
  let B := ContinuousLinearMap.smulRightL ℝ E F
  have hB (a : E →L[ℝ] ℝ) (b : F) : ‖B a b‖ ≤ ‖a‖ * ‖b‖ :=
    (ContinuousLinearMap.norm_smulRight_apply a b).le
  let V := fun s : ℝ => if s < t then
    (∫ z : E, B (frozenGradient A s x (x-z)) (u (t-s,x-z))) else 0
  have hJ : IntegrableOn V (Ioo 0 t) :=
    volterraB_time_integrable B hB (frozenGradient A) t H
      (fun hs => frozen_gradient_continuous A hac hs) (hH.2 ht).1 hH.1 hh hu hM (t,x)
  have he : V =ᵐ[volume.restrict (Ioo 0 t)]
      fun s => fderiv ℝ (lagValue A s (fun y => u (t-s,y))) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    let g := fun y : E => u (t-s,y)
    have hg : Continuous g := hu.comp (continuous_const.prodMk continuous_id)
    have h := frozen_spatial_deriv A hL ha hi hac hs.1 hg (fun _ => hM _) x
    unfold V
    rw [ite_eq_left hs.2]
    exact (integral_sub_left_eq_self (fun y => (frozenGradient A s x y).smulRight (g y))
      volume x).trans h.fderiv.symm
  refine ⟨hJ.congr he,?_⟩
  have hw : frozenPotential A u t = fun z => volterra (frozen A) t u (t,z) :=
    funext (frozenPotential_volterra A u le_rfl)
  rw [hw,← integral_congr_ae he]
  exact frozen_potential_deriv A hL ha hi hac ht hu hM t x

/-- Commuting the full spatial Hessian with the time integral. The
nonuniform bound given by differentiating the kernel twice directly
is replaced by the translated estimate. -/
theorem potential_second_integral (A : E → E ≃L[ℝ] E)
    {L : ℝ} (hL : 1 ≤ L) (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, FirstBound (fun y => (A y).symm.toContinuousLinearMap) x L)
    (hw : ∀ x, FirstBound (weight A) x L)
    (hac : Continuous (fun x => (A x).toContinuousLinearMap))
    {u : ℝ × E → F} (hu : Continuous u)
    (hU : ∀ r x, FirstBound (fun y => u (r,y)) x L) {t : ℝ} (ht : 0 < t) (x : E) :
    IntegrableOn (fun s => fderiv ℝ (fderiv ℝ (lagValue A s (fun y => u (t-s,y)))) x)
      (Ioo 0 t) ∧
      HasFDerivAt (fderiv ℝ (frozenPotential A u t))
        (∫ s in Ioo 0 t, fderiv ℝ (fderiv ℝ (lagValue A s (fun y => u (t-s,y)))) x) x := by
  let Q := fun (r : E) (s : ℝ) => fderiv ℝ (fderiv ℝ (lagValue A s (fun y => u (t-s,y)))) r
  let P := fun (r : E) (s : ℝ) => fderiv ℝ (lagValue A s (fun y => u (t-s,y))) r
  let C := 64 * L^6 * L ^ Module.finrank ℝ E * majorantMass E L
  have hL' := zero_lt_one.trans_le hL
  have hC : 0 ≤ C := by
    have h₁ := moment_nonneg (E:=E) 1
    have h₃ := moment_nonneg (E:=E) 3
    unfold C majorantMass
    positivity
  have hM (p : ℝ × E) : ‖u p‖ ≤ L := (hU p.1 p.2).val
  have hi' (y : E) := (hi y).val
  have hP := potential_gradient_integral A hL ha hi' hac hu hM ht
  have he : fderiv ℝ (frozenPotential A u t) = fun r => ∫ s in Ioo 0 t, P r s :=
    funext fun r => (hP r).2.fderiv
  have hQ (r : E) {s : ℝ} (hs : 0 < s) : ‖Q r s‖ ≤ C / Real.sqrt s :=
    frozen_spatial_hessian_bound A hL ha hi hw hac hs (hU (t-s)) r
  have hc : ContinuousOn (Q x) (Ioo 0 t) := by
    refine continuousOn_of_forall_continuousAt fun s hs => ?_
    exact (lag_second_continuous A hL ha hi' hac hu hM x hs.1 (t-s)).comp
      (f := fun s => (s,t-s)) (continuousAt_id.prodMk (continuousAt_const.sub continuousAt_id))
  have hm := hc.aestronglyMeasurable (μ:=volume) measurableSet_Ioo
  have hI := (sqrt_time_integrable hC t ht).integrable
  have hIx : IntegrableOn (Q x) (Ioo 0 t) := by
    refine hI.mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using hQ x hs.1
  refine ⟨hIx,?_⟩
  rw [he]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F:=P) (F':=Q)
    (s:=univ) univ_mem (Eventually.of_forall fun r => (hP r).1.aestronglyMeasurable)
    (hP x).1 hm ?_ hI ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact fun r _ => hQ r hs.1
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    intro r _
    have hg : Continuous (fun y => u (t-s,y)) := hu.comp (continuous_const.prodMk continuous_id)
    have hd := frozen_spatial_second A hL ha hi' hac hs.1 hg (fun _ => hM _) r
    exact hd.differentiableAt.hasFDerivAt

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
