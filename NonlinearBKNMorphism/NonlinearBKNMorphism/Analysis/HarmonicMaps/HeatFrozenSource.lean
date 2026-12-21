import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrozenContinuity
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatKernelDomination
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatGaussianMass
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrozenInterior

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Unit-time Gaussian in the frame frozen at the point `y`. -/
def frozenDensity (A : E → E ≃L[ℝ] E) (y z : E) : ℝ :=
  weight A y * kernel 1 ((A y).symm z)

omit [MeasurableSpace E] [BorelSpace E] in
theorem frozenDensity_continuous (A : E → E ≃L[ℝ] E)
    (ha : Continuous (fun x => (A x).toContinuousLinearMap)) :
    Continuous (fun p : E × E => frozenDensity A p.1 p.2) := by
  have hk : Continuous (kernel 1 : E → ℝ) := by
    rw [continuous_iff_continuousAt]
    intro x
    have h := (kernel_smooth zero_lt_one x).comp x
      (contDiffAt_id.prodMk (contDiffAt_const (c := (1:ℝ))))
    exact h.continuousAt
  have hi : Continuous (fun p : E × E => (A p.1).symm p.2) :=
    ((inverseFrame_continuous A ha).comp continuous_fst).clm_apply continuous_snd
  exact ((weight_continuous A ha).comp continuous_fst).mul (hk.comp hi)

theorem frozenDensity_mass (A : E → E ≃L[ℝ] E) (x : E) :
    (∫ z : E, frozenDensity A x z) = 1 := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) (f := (A x).symm) (f' := fun _ => (A x).symm.toContinuousLinearMap)
    MeasurableSet.univ (fun _ _ => (A x).symm.hasFDerivAt.hasFDerivWithinAt)
    (A x).symm.injective.injOn (kernel 1)
  rw [image_univ, (A x).symm.surjective.range_eq, setIntegral_univ, setIntegral_univ,
    kernel_mass zero_lt_one] at h
  exact h.symm

/-- Rescale a frozen convolution to the unit-time Gaussian. -/
theorem frozen_rescale (A : E → E ≃L[ℝ] E) (f : E → F)
    {t : ℝ} (ht : 0 < t) (x : E) :
    (∫ y : E, frozen A t x y • f y) =
    ∫ z : E, frozenDensity A (x - Real.sqrt t • z) z • f (x - Real.sqrt t • z) := by
  let R := Real.sqrt t
  have hR : 0 < R := Real.sqrt_pos.mpr ht
  let g := fun z => frozenDensity A (x - R • z) z • f (x - R • z)
  have h (z : E) : frozen A t x (x-z) • f (x-z) =
      (R ^ Module.finrank ℝ E)⁻¹ • g (R⁻¹ • z) := by
    let y := x-z
    have hs := kernel_scale ht ((A y).symm (R⁻¹ • z))
    change kernel t (R • (A y).symm (R⁻¹ • z)) =
      R⁻¹ ^ Module.finrank ℝ E * kernel 1 ((A y).symm (R⁻¹ • z)) at hs
    rw [← map_smul,smul_inv_smul₀ hR.ne',inv_pow] at hs
    unfold frozen g frozenDensity
    rw [sub_sub_cancel,smul_inv_smul₀ hR.ne']
    change (weight A y * kernel t ((A y).symm z)) • f y = _
    rw [hs, mul_left_comm, mul_smul]
  rw [← integral_sub_left_eq_self (fun y => frozen A t x y • f y) volume x]
  simp_rw [h]
  rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume g hR.le,
    inv_smul_smul₀ (pow_ne_zero _ hR.ne')]

variable [CompleteSpace F]

/-- An approximate identity for varying, eventually uniformly bounded sections.
The centers can move, and convergence of the data is needed only along points
approaching the limiting center. -/
theorem frozen_tendsto_of_bounded (A : E → E ≃L[ℝ] E)
    (ha : Continuous (fun x => (A x).toContinuousLinearMap)) {L : ℝ} (hL : 1 ≤ L)
    (ha' : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {s : ι → ℝ} {X : ι → E} {x : E}
    (hs : Tendsto s l (𝓝[>] 0)) (hX : Tendsto X l (𝓝 x))
    (u : ι → E → F) (hu : ∀ᶠ i in l, Continuous (u i))
    {M : ℝ} (hM : ∀ᶠ i in l, ∀ y, ‖u i y‖ ≤ M) {a : F}
    (hlim : ∀ y : ι → E, Tendsto y l (𝓝 x) → Tendsto (fun i => u i (y i)) l (𝓝 a)) :
    Tendsto (fun i => ∫ y : E, frozen A (s i) (X i) y • u i y) l (𝓝 a) := by
  obtain ⟨C,hC,hJ⟩ := weight_bound A hi
  let Y := fun i (z : E) => X i - Real.sqrt (s i) • z
  let H := fun i (z : E) => frozenDensity A (Y i z) z • u i (Y i z)
  have hc := frozenDensity_continuous A ha
  have hm : ∀ᶠ i in l, AEStronglyMeasurable (H i) volume := by
    filter_upwards [hu] with i hui
    have hy : Continuous (Y i) := continuous_const.sub (continuous_const.smul continuous_id)
    exact ((hc.comp (hy.prodMk continuous_id)).smul (hui.comp hy)).aestronglyMeasurable
  have hpos := zero_lt_one.trans_le hL
  have hk := kernel_integrable (E := E) (show 0 < L^2 * 1 by positivity)
  have bound : ∀ᶠ i in l, ∀ᵐ z ∂volume, ‖H i z‖ ≤
      C * (L ^ Module.finrank ℝ E * kernel (L^2*1) z) * M := by
    filter_upwards [hM] with i hiM
    refine Eventually.of_forall fun z => ?_
    let y := Y i z
    have hz : ‖z‖ ≤ L * ‖(A y).symm z‖ := by
      have h' := (A y).toContinuousLinearMap.le_opNorm ((A y).symm z)
      change ‖A y ((A y).symm z)‖ ≤ _ at h'
      rw [(A y).apply_symm_apply] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right (ha' y) (norm_nonneg _))
    have hw : 0 ≤ weight A y := abs_nonneg _
    change ‖(weight A y * kernel 1 ((A y).symm z)) • u i y‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw (kernel_nonneg _ _))]
    exact mul_le_mul (mul_le_mul (hJ y) (kernel_dilate hL zero_lt_one _ _ hz)
      (kernel_nonneg _ _) hC) (hiM y) (norm_nonneg _)
      (mul_nonneg hC (mul_nonneg (pow_nonneg hpos.le _) (kernel_nonneg _ _)))
  obtain ⟨hs0,hspos⟩ := tendsto_nhdsWithin_iff.mp hs
  have conv : ∀ᵐ z ∂volume,
      Tendsto (fun i => H i z) l (𝓝 (frozenDensity A x z • a)) := by
    refine Eventually.of_forall fun z => ?_
    have hy : Tendsto (fun i => Y i z) l (𝓝 x) := by
      simpa [Y] using hX.sub (hs0.sqrt.smul (tendsto_const_nhds (x := z)))
    have hd := hc.continuousAt.tendsto.comp (hy.prodMk_nhds (tendsto_const_nhds (x := z)))
    exact hd.smul (hlim _ hy)
  have h := tendsto_integral_filter_of_dominated_convergence _ hm bound
    (((hk.const_mul (L ^ Module.finrank ℝ E)).const_mul C).mul_const M) conv
  rw [integral_smul_const,frozenDensity_mass,one_smul] at h
  refine h.congr' ?_
  filter_upwards [hspos] with i hi'
  exact (frozen_rescale A (u i) hi' (X i)).symm

/-- The frozen convolution recovers a bounded continuous space-time source
when its time lag tends to zero from above. -/
theorem frozen_source_initial (A : E → E ≃L[ℝ] E)
    (ha : Continuous (fun x => (A x).toContinuousLinearMap)) {L : ℝ} (hL : 1 ≤ L)
    (ha' : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (u : ℝ × E → F) (hu : Continuous u) {M : ℝ} (hM : ∀ p, ‖u p‖ ≤ M) (t : ℝ) (x : E) :
    Tendsto (fun s : ℝ => ∫ y : E, frozen A s x y • u (t-s,y)) (𝓝[>] 0) (𝓝 (u (t,x))) := by
  refine frozen_tendsto_of_bounded A ha hL ha' hi (s := id) tendsto_id
    (tendsto_const_nhds (x := x)) (fun s y => u (t-s,y))
    (.of_forall fun _ => hu.comp (continuous_const.prodMk continuous_id))
    (M := M) (.of_forall fun _ y => hM _) ?_
  intro y hy
  have hs : Tendsto (fun s : ℝ => t-s) (𝓝[>] 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0)))
  exact hu.continuousAt.tendsto.comp (hs.prodMk_nhds hy)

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


/-- Extension at lag zero using the unit-time change of variables. -/
def extendedLag (A : E → E ≃L[ℝ] E) (u : ℝ × E → F) (x : E) (s r : ℝ) : F :=
  ∫ z : E, frozenDensity A (x - Real.sqrt s • z) z • u (r,x - Real.sqrt s • z)

omit [FiniteDimensional ℝ F] in
theorem extendedLag_eq (A : E → E ≃L[ℝ] E) (u : ℝ × E → F) (x : E) {s : ℝ}
    (hs : 0 < s) (r : ℝ) :
    extendedLag A u x s r = ∫ y, frozen A s x y • u (r,y) :=
  (frozen_rescale A (fun y => u (r,y)) hs x).symm

theorem extendedLag_zero (A : E → E ≃L[ℝ] E) (u : ℝ × E → F) (x : E) (r : ℝ) :
    extendedLag A u x 0 r = u (r,x) := by
  unfold extendedLag
  simp only [Real.sqrt_zero,zero_smul,sub_zero]
  rw [integral_smul_const,frozenDensity_mass,one_smul]

omit [FiniteDimensional ℝ F] in
theorem extendedLag_continuous (A : E → E ≃L[ℝ] E)
    {L : ℝ} (hL : 1 ≤ L) (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    (hac : Continuous (fun x => (A x).toContinuousLinearMap)) {u : ℝ × E → F}
    (hu : Continuous u) {M : ℝ} (hM : ∀ p, ‖u p‖ ≤ M) (x : E) :
    Continuous (fun p : ℝ × ℝ => extendedLag A u x p.1 p.2) := by
  obtain ⟨C,hC,hJ⟩ := weight_bound A hi
  have hL' := zero_lt_one.trans_le hL
  let Y := fun (p : ℝ × ℝ) (z : E) => x - Real.sqrt p.1 • z
  let W := fun (p : ℝ × ℝ) (z : E) => frozenDensity A (Y p z) z • u (p.2,Y p z)
  have hD := frozenDensity_continuous A hac
  have hm (p : ℝ × ℝ) : AEStronglyMeasurable (W p) volume := by
    have hy : Continuous (Y p) := continuous_const.sub (continuous_const.smul continuous_id)
    have h : Continuous (W p) := (hD.comp (hy.prodMk continuous_id)).smul (hu.comp (continuous_const.prodMk hy))
    exact h.aestronglyMeasurable
  have hd (p : ℝ × ℝ) (z : E) : ‖W p z‖ ≤
      C * (L ^ Module.finrank ℝ E * kernel (L^2*1) z) * M := by
    let y := Y p z
    have hz : ‖z‖ ≤ L * ‖(A y).symm z‖ := by
      have h := (A y).toContinuousLinearMap.le_opNorm ((A y).symm z)
      rw [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] at h
      exact h.trans (mul_le_mul_of_nonneg_right (ha _) (norm_nonneg _))
    have hw : 0 ≤ weight A y := abs_nonneg _
    change ‖(weight A y * kernel 1 ((A y).symm z)) • u (p.2,y)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw (kernel_nonneg _ _))]
    exact mul_le_mul (mul_le_mul (hJ y) (kernel_dilate hL zero_lt_one _ _ hz)
      (kernel_nonneg _ _) hC) (hM _) (norm_nonneg _)
      (mul_nonneg hC (mul_nonneg (pow_nonneg hL'.le _) (kernel_nonneg _ _)))
  have hq (z : E) : Continuous (fun p => W p z) := by
    have hy : Continuous (fun p => Y p z) :=
      continuous_const.sub (continuous_fst.sqrt.smul continuous_const)
    have h : Continuous (fun p => W p z) := (hD.comp (hy.prodMk continuous_const)).smul (hu.comp (continuous_snd.prodMk hy))
    exact h
  have hk := kernel_integrable (E := E) (show 0 < L^2 * 1 by positivity)
  refine continuous_iff_continuousAt.mpr fun p =>
    continuousAt_of_dominated (F:=W) (Eventually.of_forall hm)
      (Eventually.of_forall fun q => Eventually.of_forall (hd q))
      (((hk.const_mul (L ^ Module.finrank ℝ E)).const_mul C).mul_const M) ?_
  exact Eventually.of_forall fun z => (hq z).continuousAt

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
