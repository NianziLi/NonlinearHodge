import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrozenInitial
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrozenContinuity
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatKernelDomination
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatGaussianScaling
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The integrable singularity at time zero. No continuity of the
spatial integral in time or assigned value at t = 0 is needed. -/
theorem integrate_time_bound (D : ℝ → E → ℝ)
    (hd : ∀ t : ℝ, 0 < t → ∀ y, ContinuousAt (fun p : ℝ × E => D p.1 p.2) (t,y))
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t : ℝ, 0 < t → (∫ y : E, |D t y|) ≤ C / Real.sqrt t)
    {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t => ∫ y : E, |D t y|) (Ioo 0 T) ∧
    (∫ t in Ioo 0 T, ∫ y : E, |D t y|) ≤ 2 * C * Real.sqrt T := by
  classical
  let g := fun t : ℝ => C / Real.sqrt t
  let G := fun t : ℝ => 2 * C * Real.sqrt t
  have hg : Continuous G := continuous_const.mul Real.continuous_sqrt
  have hdg (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt G (g t) t := by
    have he : (2*C) * (1 / (2 * Real.sqrt t)) = g t := by
      simp only [g,div_eq_mul_inv,mul_inv_rev]
      ring
    rw [← he]
    exact (Real.hasDerivAt_sqrt ht.1.ne').const_mul _
  have hgi : IntervalIntegrable g volume 0 T := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg hg.continuousOn
    · rw [min_eq_left hT.le,max_eq_right hT.le]
      exact hdg
    · exact fun t _ => div_nonneg hC (Real.sqrt_nonneg t)
  have hgo : Integrable g (volume.restrict (Ioo 0 T)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp hgi
  have he : (∫ t in Ioo 0 T, g t) = 2 * C * Real.sqrt T := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hg.continuousOn hdg hgi]
    simp [G]
  let U := {p : ℝ × E | 0 < p.1}
  let B := U.piecewise (fun p : ℝ × E => |D p.1 p.2|) (fun _ => 0)
  have hu : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hB : StronglyMeasurable B := by
    apply Measurable.stronglyMeasurable
    apply ContinuousOn.measurable_piecewise _ continuousOn_const hu.measurableSet
    exact fun p hp => (hd p.1 hp p.2).abs.continuousWithinAt
  let F := fun t => ∫ y : E, |D t y|
  have hF : AEStronglyMeasurable F (volume.restrict (Ioo 0 T)) := by
    apply (hB.integral_prod_right' (ν:=volume)).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    apply integral_congr_ae
    filter_upwards with y
    exact piecewise_eq_of_mem _ _ _ (show (t,y) ∈ U from ht.1)
  have h₁ : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ F t :=
    Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _
  have h₂ : F ≤ᵐ[volume.restrict (Ioo 0 T)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hb t ht.1
  have hi := hgo.mono_nonneg hF h₁ h₂
  exact ⟨hi,(integral_mono_ae hi hgo h₂).trans_eq he⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end


/-!
# Linear heat flow in a chart and the frozen coefficient error

The principal part is a sum of squares in a moving frame A, with
first-order drift b. Freeze the principal symbol at the integration
variable y. The Lipschitz variation supplies the factor |x-y| that
makes the error integrable at small times. All bounds are uniform in x.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix


set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {ι : Type*} [Fintype ι]


theorem defect_majorized (e : OrthonormalBasis ι ℝ E) (A : E → E ≃L[ℝ] E)
    (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hl : ∀ x y, ‖(A x).toContinuousLinearMap - (A y).toContinuousLinearMap‖ ≤ L * ‖x-y‖)
    (hb : ∀ x, ‖b x‖ ≤ L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {t : ℝ}, 0 < t → ∀ x y : E,
      |defect e A b t x y| ≤ D * majorant (L*L) t (x-y) := by
  have h₀ : 0 ≤ L := zero_le_one.trans hL
  have h₁ : L ≤ L*L := le_mul_of_one_le_right h₀ hL
  obtain ⟨M,hM,hdef⟩ := kernel_defect_bound e (L*L) (hL.trans h₁)
  obtain ⟨J,hJ,hwt⟩ := weight_bound A hi
  refine ⟨J*M,mul_nonneg hJ hM,?_⟩
  intro t ht x y
  let d := x-y
  let r := (A y).symm d
  let v := fun i => (A y).symm (A x (e i))
  have hP (z : E) : ‖(A y).symm z‖ ≤ L * ‖z‖ :=
    ((A y).symm.toContinuousLinearMap.le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (hi y) (norm_nonneg z))
  have hQ (p z : E) : ‖A p z‖ ≤ L * ‖z‖ :=
    ((A p).toContinuousLinearMap.le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (ha p) (norm_nonneg z))
  have hr : ‖r‖ ≤ L*L * ‖d‖ :=
    (hP d).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg d))
  have hd : ‖d‖ ≤ L*L * ‖r‖ := by
    have h := hQ y r
    rw [show A y r = d from (A y).apply_symm_apply d] at h
    exact h.trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  have hv (i : ι) : ‖v i‖ ≤ L*L := by
    have h := hQ x (e i)
    rw [e.orthonormal.1 i, mul_one] at h
    exact (hP _).trans (mul_le_mul_of_nonneg_left h h₀)
  have hdiff (i : ι) : ‖v i - e i‖ ≤ L*L * ‖d‖ := by
    let D := (A x).toContinuousLinearMap - (A y).toContinuousLinearMap
    have hD : ‖D (e i)‖ ≤ L * ‖d‖ := by
      have h := D.le_opNorm (e i)
      rw [e.orthonormal.1 i, mul_one] at h
      exact h.trans (hl x y)
    have he : v i - e i = (A y).symm (D (e i)) := by
      change _ = (A y).symm (A x (e i) - A y (e i))
      rw [map_sub, ContinuousLinearEquiv.symm_apply_apply]
    rw [he,mul_assoc]
    exact (hP _).trans (mul_le_mul_of_nonneg_left hD h₀)
  have hz := (hP (b x)).trans (mul_le_mul_of_nonneg_left (hb x) h₀)
  have h := hdef ht r d ((A y).symm (b x)) v hr hd hv hdiff hz
  rw [defect_formula e A b ht,abs_mul,abs_of_nonneg (show 0 ≤ weight A y from abs_nonneg _),
    mul_assoc]
  exact mul_le_mul (hwt y) h (abs_nonneg _) hJ

variable [MeasurableSpace E] [BorelSpace E]


omit [MeasurableSpace E] [BorelSpace E] in
private theorem section_continuous (e : OrthonormalBasis ι ℝ E) (A : E → E ≃L[ℝ] E)
    (b : E → E) (ha : Continuous (fun x => (A x).toContinuousLinearMap))
    (hb : Continuous b) {t : ℝ} (ht : 0 < t) (x y : E) :
    ContinuousAt (fun p : ℝ × E => defect e A b p.1 x p.2) (t,y) := by
  let f := fun p : ℝ × E => (p.1,x,p.2)
  let g := fun p : ℝ × E × E => defect e A b p.1 p.2.1 p.2.2
  have hp : ContinuousAt f (t,y) := continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd)
  have hq : ContinuousAt g (f (t,y)) := defect_continuous e A b ha hb ht x y
  exact ContinuousAt.comp (x := (t,y)) (f := f) (g := g) hq hp

private theorem spatial_integral_bound (e : OrthonormalBasis ι ℝ E) (A : E → E ≃L[ℝ] E)
    (b : E → E) {L D : ℝ} (hLp : 0 < L)
    (hA : Continuous (fun x => (A x).toContinuousLinearMap)) (hc : Continuous b)
    {t : ℝ} (ht : 0 < t) (x : E)
    (hd : ∀ y, |defect e A b t x y| ≤ D * majorant (L*L) t (x-y)) :
    Integrable (defect e A b t x) ∧
      (∫ y, |defect e A b t x y|) ≤ D * majorantMass E (L*L) / Real.sqrt t := by
  obtain ⟨hint,hm⟩ := majorant_integral (E := E) (mul_pos hLp hLp) ht
  have hDom := (hint.comp_sub_left x).const_mul D
  have hct : Continuous (defect e A b t x) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (defect_continuous e A b hA hc ht x y).comp
      (f := fun z : E => (t,x,z))
        (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))
  have hdd : Integrable (defect e A b t x) :=
    hDom.mono' hct.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]
      exact hd y)
  refine ⟨hdd,(integral_mono hdd.abs hDom hd).trans ?_⟩
  rw [integral_const_mul,integral_sub_left_eq_self (majorant (L*L) t) volume x,hm]
  exact le_of_eq (mul_div_assoc D _ _).symm

theorem defect_integral_bound (e : OrthonormalBasis ι ℝ E) (A : E → E ≃L[ℝ] E)
    (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hl : ∀ x y, ‖(A x).toContinuousLinearMap - (A y).toContinuousLinearMap‖ ≤ L * ‖x-y‖)
    (hb : ∀ x, ‖b x‖ ≤ L) (hc : Continuous b) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ {t : ℝ}, 0 < t → ∀ x : E, Integrable (defect e A b t x) ∧
        (∫ y, |defect e A b t x y|) ≤ C / Real.sqrt t) ∧
      ∀ {T : ℝ}, 0 < T → ∀ x : E,
        IntegrableOn (fun t => ∫ y, |defect e A b t x y|) (Ioo 0 T) ∧
        (∫ t in Ioo 0 T, ∫ y, |defect e A b t x y|) ≤ 2*C * Real.sqrt T := by
  obtain ⟨D,hD,hd⟩ := defect_majorized e A b hL ha hi hl hb
  have hLp := zero_lt_one.trans_le hL
  have hA : LipschitzWith ⟨L,hLp.le⟩ (fun x => (A x).toContinuousLinearMap) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    exact hl x y
  let C := D * majorantMass E (L*L)
  have hC : 0 ≤ C := by
    have h₃ := moment_nonneg (E := E) 3
    have h₁ := moment_nonneg (E := E) 1
    unfold C majorantMass
    positivity
  have bound {t : ℝ} (ht : 0 < t) (x : E) :
      Integrable (defect e A b t x) ∧ (∫ y, |defect e A b t x y|) ≤ C / Real.sqrt t := by
    exact spatial_integral_bound e A b hLp hA.continuous hc ht x (hd ht x)
  refine ⟨C,hC,bound,?_⟩
  intro T hT x
  exact integrate_time_bound (defect e A b · x) (fun _ ht y =>
    section_continuous e A b hA.continuous hc ht x y) hC (fun _ ht => (bound ht x).2) hT

/-- Smooth positive-time heat flow for each prescribed continuous compactly
supported vector-valued function, with its exact initial trace and estimates. -/
theorem euclideanHeatSolution (e : OrthonormalBasis ι ℝ E)
    {f : E → F} (hf : Continuous f) (hc : HasCompactSupport f) :
    (∀ x, Tendsto (fun p : E × ℝ => evolve f p.2 p.1)
      (𝓝[univ ×ˢ Ioi (0:ℝ)] (x,0)) (𝓝 (f x))) ∧
    ∀ {t : ℝ}, 0 < t → ∀ x : E,
      ContDiffAt ℝ ∞ (fun p : E × ℝ => evolve f p.2 p.1) (x,t) ∧
      HasDerivAt (fun s => evolve f s x)
        (∑ i, fderiv ℝ (fderiv ℝ (evolve f t)) x (e i) (e i)) t ∧
      ∀ M : ℝ, (∀ y, ‖f y‖ ≤ M) →
        ‖evolve f t x‖ ≤ M ∧ ‖fderiv ℝ (evolve f t) x‖ ≤ moment E 1 * M / (2 * Real.sqrt t) :=
  ⟨evolve_initial hf hc, fun ht x =>
    ⟨evolve_smooth hf hc ht x, evolve_heat hf hc ht x e, fun _ hb =>
      ⟨evolve_bound hb ht x, evolve_gradient hf hc hb ht x⟩⟩⟩


/-- The Euclidean initial-value solution and the parametrix for a bounded
Lipschitz frame with bounded inverse and bounded continuous drift.
The same constant controls the integrated residual for every center. -/
theorem heatGaussianParametrix (e : OrthonormalBasis ι ℝ E)
    (A : E → E ≃L[ℝ] E) (b : E → E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hl : ∀ x y, ‖(A x).toContinuousLinearMap - (A y).toContinuousLinearMap‖ ≤ L * ‖x-y‖)
    (hb : ∀ x, ‖b x‖ ≤ L) (hc : Continuous b) :
    (∀ f : E → F, Continuous f → HasCompactSupport f →
      (∀ x, Tendsto (fun p : E × ℝ => evolve f p.2 p.1)
        (𝓝[univ ×ˢ Ioi (0:ℝ)] (x,0)) (𝓝 (f x))) ∧
      (∀ {t : ℝ}, 0 < t → ∀ x : E,
        ContDiffAt ℝ ∞ (fun p : E × ℝ => evolve f p.2 p.1) (x,t) ∧
        HasDerivAt (fun s => evolve f s x)
          (∑ i, fderiv ℝ (fderiv ℝ (evolve f t)) x (e i) (e i)) t ∧
        ∀ M : ℝ, (∀ y, ‖f y‖ ≤ M) →
          ‖evolve f t x‖ ≤ M ∧ ‖fderiv ℝ (evolve f t) x‖ ≤ moment E 1 * M / (2 * Real.sqrt t)) ∧
      ∀ x, Tendsto (fun p : E × ℝ => ∫ y : E, frozen A p.2 p.1 y • f y)
        (𝓝[univ ×ˢ Ioi (0:ℝ)] (x,0)) (𝓝 (f x))) ∧
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ {t : ℝ}, 0 < t → ∀ x : E, Integrable (defect e A b t x) ∧
        (∫ y, |defect e A b t x y|) ≤ C / Real.sqrt t) ∧
      ∀ {T : ℝ}, 0 < T → ∀ x : E,
        IntegrableOn (fun t => ∫ y, |defect e A b t x y|) (Ioo 0 T) ∧
        (∫ t in Ioo 0 T, ∫ y, |defect e A b t x y|) ≤ 2*C * Real.sqrt T := by
  have hA : LipschitzWith ⟨L,zero_le_one.trans hL⟩ (fun x => (A x).toContinuousLinearMap) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    exact hl x y
  refine ⟨?_,defect_integral_bound e A b hL ha hi hl hb hc⟩
  intro f hf hfc
  have h := euclideanHeatSolution e hf hfc
  exact ⟨h.1,h.2,frozen_initial A hA.continuous hL ha hi hf hfc⟩
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
