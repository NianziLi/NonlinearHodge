import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrozenTranslation
import Mathlib.Analysis.Calculus.MeanValue
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrozenSecond
import Mathlib.Tactic.Abel

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology NNReal
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The mean-value inequality in the translated variable yields an integrable
time singularity for the spatial Hessian. -/
theorem frozen_spatial_hessian_bound (A : E → E ≃L[ℝ] E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, FirstBound (fun y => (A y).symm.toContinuousLinearMap) x L)
    (hw : ∀ x, FirstBound (weight A) x L)
    (hac : Continuous (fun x => (A x).toContinuousLinearMap)) {s : ℝ} (hs : 0 < s)
    {g : E → F} (hg : ∀ x, FirstBound g x L) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fun w => ∫ y, frozen A s w y • g y)) x‖ ≤
      (64 * L^6 * L ^ Module.finrank ℝ E) * majorantMass E L / Real.sqrt s := by
  let K := 64 * L^6 * L ^ Module.finrank ℝ E
  let M := fun z => K * majorant L s (z : E)
  have hL' := zero_lt_one.trans_le hL
  have HK := majorant_integral (E:=E) hL' hs
  have hM : Integrable M := HK.1.const_mul K
  have he : (∫ z, M z) = K * majorantMass E L / Real.sqrt s := by
    unfold M
    rw [integral_const_mul,HK.2,mul_div_assoc]
  have H (z x : E) : FirstBound (translatedGradient A s g z) x (M z) :=
    translatedGradient_bound A hL ha hi hw hs hg z x
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun y => (hg y).diff.continuousAt
  have hi' (y : E) := (hi y).val
  have hiG (x : E) : Integrable (fun z => translatedGradient A s g z x) := by
    have hR : Continuous (fun z => frozenGradient A s x (x-z)) := by
      refine continuous_iff_continuousAt.mpr fun z => ?_
      exact (frozen_gradient_continuous A hac hs x (x-z)).comp
        (f := fun w => (s,x,x-w)) (continuousAt_const.prodMk_nhds
          (continuousAt_const.prodMk_nhds (continuousAt_const.sub continuousAt_id)))
    have h' : Continuous (fun z => translatedGradient A s g z x) :=
      ((ContinuousLinearMap.smulRightL ℝ E F).continuous.comp hR).clm_apply
        (hc.comp (continuous_const.sub continuous_id))
    exact hM.mono' h'.aestronglyMeasurable (Eventually.of_forall fun z => (H z x).val)
  let G := fderiv ℝ (fun w => ∫ y, frozen A s w y • g y)
  have heq (x : E) : G x = ∫ z, translatedGradient A s g z x := by
    have hh := frozen_spatial_deriv A hL ha hi' hac hs hc (fun y => (hg y).val) x
    exact hh.fderiv.trans (integral_sub_left_eq_self
      (fun y => (frozenGradient A s x y).smulRight (g y)) volume x).symm
  have hM0 : 0 ≤ ∫ z, M z := integral_nonneg fun z => (H z 0).nonneg
  have hG : LipschitzWith ⟨∫ z, M z,hM0⟩ G := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [dist_eq_norm,dist_eq_norm,heq p,heq q,← integral_sub (hiG p) (hiG q)]
    refine (norm_integral_le_of_norm_le (hM.mul_const ‖p-q‖) ?_).trans_eq (integral_mul_const _ _)
    refine Eventually.of_forall fun z => ?_
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun r _ => (H z r).diff) (fun r _ => (H z r).der) (mem_univ q) (mem_univ p)
  exact (norm_fderiv_le_of_lipschitz ℝ (x₀:=x) hG).trans_eq he

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end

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


/-- A spatial convolution with lag s. -/
def lagValue (A : E → E ≃L[ℝ] E) (s : ℝ) (g : E → F) (x : E) :=
  ∫ y, frozen A s x y • g y

/-- The variable-coefficient trace evaluated at a fixed spatial point. -/
def symbolTrace (v : ι → E) : (E →L[ℝ] E →L[ℝ] F) →L[ℝ] F :=
  ∑ i, (ContinuousLinearMap.apply ℝ F (v i)).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] F) (v i))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
theorem symbolTrace_apply (v : ι → E) (H : E →L[ℝ] E →L[ℝ] F) :
    symbolTrace v H = ∑ i, H (v i) (v i) := by
  rw [symbolTrace,sum_apply]
  rfl

theorem first_lag_integrable (A : E → E ≃L[ℝ] E)
    {L : ℝ} (hL : 1 ≤ L) (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hac : Continuous (fun x => (A x).toContinuousLinearMap))
    {s : ℝ} (hs : 0 < s) {g : E → F} (hg : Continuous g)
    {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) (x : E) :
    Integrable (fun y => (frozenGradient A s x y).smulRight (g y)) := by
  obtain ⟨D,hD,hg'⟩ := frozen_gradient_bound A hL ha hi
  have hL' := zero_lt_one.trans_le hL
  have hk := (majorant_integral (E:=E) hL' hs).1.comp_sub_left x
  have hd : Continuous (fun y : E => frozenGradient A s x y) :=
    continuous_iff_continuousAt.mpr fun y =>
      (frozen_gradient_continuous A hac hs x y).comp (f := fun z => (s,x,z))
        (continuousAt_const.prodMk_nhds (continuousAt_const.prodMk_nhds continuousAt_id))
  have hm : Continuous (fun y : E => (frozenGradient A s x y).smulRight (g y)) :=
    ((ContinuousLinearMap.smulRightL ℝ E F).continuous.comp hd).clm_apply hg
  refine ((hk.const_mul D).mul_const M).mono' hm.aestronglyMeasurable ?_
  refine Eventually.of_forall fun y => ?_
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_mul (hg' hs x y) (hM y) (norm_nonneg _) ((norm_nonneg _).trans (hg' hs x y))

/-- The identity at fixed lag is obtained by integrating the actual
pointwise differentiated kernel. -/
theorem lagEquation (e : OrthonormalBasis ι ℝ E) (A : E → E ≃L[ℝ] E) (b : E → E)
    {L : ℝ} (hL : 1 ≤ L) (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hac : Continuous (fun x => (A x).toContinuousLinearMap))
    {s : ℝ} (hs : 0 < s) {g : E → F} (hg : Continuous g)
    {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) (x : E) :
    HasDerivAt (fun a => lagValue A a g x)
      (symbolTrace (fun i => A x (e i)) (fderiv ℝ (fderiv ℝ (lagValue A s g)) x) +
        fderiv ℝ (lagValue A s g) x (b x) + ∫ y, defect e A b s x y • g y) s := by
  let Q := fun y => fderiv ℝ (fderiv ℝ (fun z => frozen A s z y • g y)) x
  let G := fun y => (frozenGradient A s x y).smulRight (g y)
  let D := fun y => deriv (fun a => frozen A a x y • g y) s
  let S := symbolTrace (F:=F) (fun i => A x (e i))
  let B := ContinuousLinearMap.apply ℝ F (b x)
  have hQ : Integrable Q := frozen_spatial_second_integrable A hL ha hi hac hs hg hM x
  have hG : Integrable G := first_lag_integrable A hL ha hi hac hs hg hM x
  have hD : Integrable D := frozen_spatial_time_integrable A hL ha hi hac hs hg hM x
  have he : (fun y => defect e A b s x y • g y) = fun y => D y - S (Q y) - B (G y) := by
    funext y
    unfold D S Q B G
    rw [symbolTrace_apply,frozen_second_smul A hs,frozen_time_smul A hs]
    unfold defect
    rw [sub_smul,sub_smul,Finset.sum_smul]
    rfl
  have h₁ : fderiv ℝ (lagValue A s g) x = ∫ y, G y :=
    (frozen_spatial_deriv A hL ha hi hac hs hg hM x).fderiv
  have h₂ : fderiv ℝ (fderiv ℝ (lagValue A s g)) x = ∫ y, Q y :=
    (frozen_spatial_second A hL ha hi hac hs hg hM x).fderiv
  have h₃ := frozen_spatial_time A hL ha hi hac hs hg hM x
  have hDS : Integrable (fun y => D y - S (Q y)) := hD.sub (S.integrable_comp hQ)
  rw [h₂,h₁,he,integral_sub hDS (B.integrable_comp hG),
    integral_sub hD (S.integrable_comp hQ),S.integral_comp_comm hQ,B.integral_comp_comm hG]
  change HasDerivAt _ (S (∫ y, Q y) + B (∫ y, G y) +
    ((∫ y, D y) - S (∫ y, Q y) - B (∫ y, G y))) s
  rw [show S (∫ y, Q y) + B (∫ y, G y) +
      ((∫ y, D y) - S (∫ y, Q y) - B (∫ y, G y)) = ∫ y, D y by abel]
  exact h₃

omit [FiniteDimensional ℝ F] in
/-- Uniform control of the gradient for a fixed positive lag. -/
theorem lagGradientBound (A : E → E ≃L[ℝ] E)
    {L : ℝ} (hL : 1 ≤ L) (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hac : Continuous (fun x => (A x).toContinuousLinearMap)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ}, 0 < s → ∀ g : E → F, Continuous g →
      (∀ y, ‖g y‖ ≤ L) → ∀ x : E, ‖fderiv ℝ (lagValue A s g) x‖ ≤ C / Real.sqrt s := by
  obtain ⟨D,hD,hK⟩ := frozen_gradient_bound A hL ha hi
  have hL' := zero_lt_one.trans_le hL
  have hn : 0 ≤ majorantMass E L := by
    have h₁ := moment_nonneg (E:=E) 1
    have h₃ := moment_nonneg (E:=E) 3
    unfold majorantMass
    positivity
  refine ⟨D * majorantMass E L * L,by positivity,?_⟩
  intro s hs g hg hM x
  have h₀ : fderiv ℝ (lagValue A s g) x =
      ∫ y, (frozenGradient A s x y).smulRight (g y) :=
    (frozen_spatial_deriv A hL ha hi hac hs hg hM x).fderiv
  rw [h₀]
  have hk := majorant_integral (E:=E) hL' hs
  refine (norm_integral_le_of_norm_le
    (((hk.1.comp_sub_left x).const_mul D).mul_const L) ?_).trans_eq ?_
  · refine Eventually.of_forall fun y => ?_
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul (hK hs x y) (hM y) (norm_nonneg _) ((norm_nonneg _).trans (hK hs x y))
  · rw [integral_mul_const,integral_const_mul,
      integral_sub_left_eq_self (majorant L s) volume x,hk.2]
    ring

/-- The trace identity and the translated Hessian estimate control the
time derivative by a time-integrable function, uniformly in the source. -/
theorem lagDerivativeBound (e : OrthonormalBasis ι ℝ E) (A : E → E ≃L[ℝ] E) (b : E → E)
    {L : ℝ} (hL : 1 ≤ L) (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, FirstBound (fun y => (A y).symm.toContinuousLinearMap) x L)
    (hw : ∀ x, FirstBound (weight A) x L)
    (hl : ∀ x y, ‖(A x).toContinuousLinearMap - (A y).toContinuousLinearMap‖ ≤ L * ‖x-y‖)
    (hb : ∀ x, ‖b x‖ ≤ L) (hc : Continuous b) (x : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ}, 0 < s → ∀ g : E → F,
      (∀ y, FirstBound g y L) → ‖deriv (fun a => lagValue A a g x) s‖ ≤ C / Real.sqrt s := by
  have hA : LipschitzWith ⟨L,zero_le_one.trans hL⟩ (fun x => (A x).toContinuousLinearMap) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    exact hl x y
  have hL' := zero_lt_one.trans_le hL
  have hi' (y : E) := (hi y).val
  obtain ⟨R,hR,hR',_⟩ := defect_integral_bound e A b hL ha hi' hl hb hc
  obtain ⟨G,hG,hG'⟩ := lagGradientBound (F:=F) A hL ha hi' hA.continuous
  let H := (64 * L^6 * L ^ Module.finrank ℝ E) * majorantMass E L
  have hH : 0 ≤ H := by
    have h₁ := moment_nonneg (E:=E) 1
    have h₃ := moment_nonneg (E:=E) 3
    unfold H majorantMass
    positivity
  let S := symbolTrace (F:=F) (fun i => A x (e i))
  refine ⟨‖S‖ * H + G * L + R * L, by positivity,?_⟩
  intro s hs g hg
  have hgc := continuous_iff_continuousAt.mpr (fun y => (hg y).diff.continuousAt)
  have hgv (y : E) := (hg y).val
  rw [(lagEquation e A b hL ha hi' hA.continuous hs hgc hgv x).deriv]
  have hr : ‖∫ y, defect e A b s x y • g y‖ ≤ (R / Real.sqrt s) * L := by
    have h₀ := hR' hs x
    refine (norm_integral_le_of_norm_le (h₀.1.abs.mul_const L) ?_).trans ?_
    · refine Eventually.of_forall fun y => ?_
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hgv y) (abs_nonneg _)
    · rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right h₀.2 hL'.le
  have h₁ := ((fderiv ℝ (lagValue A s g) x).le_opNorm (b x)).trans
    (mul_le_mul (hG' hs g hgc hgv x) (hb x) (norm_nonneg _) (by positivity))
  have h₂ : ‖S (fderiv ℝ (fderiv ℝ (lagValue A s g)) x)‖ ≤ ‖S‖ * (H / Real.sqrt s) :=
    (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (frozen_spatial_hessian_bound A hL ha hi hw hA.continuous hs hg x) (norm_nonneg _))
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₂ h₁))
    hr).trans_eq (by ring))
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
