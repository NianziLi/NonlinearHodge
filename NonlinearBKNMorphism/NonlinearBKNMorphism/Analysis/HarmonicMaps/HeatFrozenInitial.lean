import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrozenContinuity
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatKernelDomination
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatGaussianMass
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.GCongr

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def unitIntegrand (A : E → E ≃L[ℝ] E) (f : E → F) (y z : E) : F :=
  (weight A y * kernel 1 ((A y).symm z)) • f y

private lemma unit_continuous (A : E → E ≃L[ℝ] E)
    (ha : Continuous (fun x => (A x).toContinuousLinearMap))
    {f : E → F} (hf : Continuous f) :
    Continuous (fun p : E × E => unitIntegrand A f p.1 p.2) := by
  have hk : Continuous (kernel 1 : E → ℝ) := by
    rw [continuous_iff_continuousAt]
    intro x
    have h := (kernel_smooth zero_lt_one x).comp x
      (contDiffAt_id.prodMk (contDiffAt_const (c := (1:ℝ))))
    exact h.continuousAt
  have hi : Continuous (fun p : E × E => (A p.1).symm p.2) :=
    ((inverseFrame_continuous A ha).comp continuous_fst).clm_apply continuous_snd
  exact (((weight_continuous A ha).comp continuous_fst).mul
    (hk.comp hi)).smul (hf.comp continuous_fst)

variable [MeasurableSpace E] [BorelSpace E]

private theorem frozen_scale (A : E → E ≃L[ℝ] E) (f : E → F)
    {t : ℝ} (ht : 0 < t) (x : E) :
    (∫ y : E, frozen A t x y • f y) =
    ∫ z : E, unitIntegrand A f (x - Real.sqrt t • z) z := by
  let R := Real.sqrt t
  have hR : 0 < R := Real.sqrt_pos.mpr ht
  let g := fun z => unitIntegrand A f (x - R • z) z
  have h (z : E) : frozen A t x (x-z) • f (x-z) =
      (R ^ Module.finrank ℝ E)⁻¹ • g (R⁻¹ • z) := by
    let y := x-z
    have hs := kernel_scale ht ((A y).symm (R⁻¹ • z))
    change kernel t (R • (A y).symm (R⁻¹ • z)) =
      R⁻¹ ^ Module.finrank ℝ E * kernel 1 ((A y).symm (R⁻¹ • z)) at hs
    rw [← map_smul,smul_inv_smul₀ hR.ne',inv_pow] at hs
    unfold frozen g unitIntegrand
    rw [sub_sub_cancel,smul_inv_smul₀ hR.ne']
    change (weight A y * kernel t ((A y).symm z)) • f y = _
    rw [hs, mul_left_comm, mul_smul]
  rw [← integral_sub_left_eq_self (fun y => frozen A t x y • f y) volume x]
  simp_rw [h]
  rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume g hR.le,
    inv_smul_smul₀ (pow_ne_zero _ hR.ne')]

private lemma unit_mass (A : E → E ≃L[ℝ] E) (x : E) :
    (∫ z : E, weight A x * kernel 1 ((A x).symm z)) = 1 := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) (f := (A x).symm) (f' := fun _ => (A x).symm.toContinuousLinearMap)
    MeasurableSet.univ (fun _ _ => (A x).symm.hasFDerivAt.hasFDerivWithinAt)
    (A x).symm.injective.injOn (kernel 1)
  rw [image_univ, (A x).symm.surjective.range_eq, setIntegral_univ, setIntegral_univ,
    kernel_mass zero_lt_one] at h
  exact h.symm

/-- Continuous compactly supported data are recovered jointly in
space and positive time. Only continuity and uniform two-sided frame
bounds enter the proof. -/
theorem frozen_initial [FiniteDimensional ℝ F] (A : E → E ≃L[ℝ] E)
    (ha : Continuous (fun x => (A x).toContinuousLinearMap)) {L : ℝ} (hL : 1 ≤ L)
    (ha' : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L)
    {f : E → F} (hf : Continuous f) (hc : HasCompactSupport f) (x : E) :
    Tendsto (fun p : E × ℝ => ∫ y : E, frozen A p.2 p.1 y • f y)
      (𝓝[univ ×ˢ Ioi (0:ℝ)] (x,0)) (𝓝 (f x)) := by
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hf
  obtain ⟨C,hC,hJ⟩ := weight_bound A hi
  let U := 𝓝[univ ×ˢ Ioi (0:ℝ)] (x,0)
  let H := fun (p : E × ℝ) (z : E) => unitIntegrand A f (p.1 - Real.sqrt p.2 • z) z
  have hc' := unit_continuous A ha hf
  have hm : ∀ᶠ p in U, AEStronglyMeasurable (H p) volume := by
    refine Eventually.of_forall fun p => Continuous.aestronglyMeasurable ?_
    have hφ : Continuous (fun z : E => (p.1 - Real.sqrt p.2 • z,z)) :=
      (continuous_const.sub (continuous_const.smul continuous_id)).prodMk continuous_id
    have hh := hc'.comp hφ
    exact hh
  have hpos := zero_lt_one.trans_le hL
  have hk := kernel_integrable (E := E) (show 0 < L^2 * 1 by positivity)
  have hbd (y z : E) : ‖unitIntegrand A f y z‖ ≤
      C * (L ^ Module.finrank ℝ E * kernel (L^2*1) z) * M := by
    have hz : ‖z‖ ≤ L * ‖(A y).symm z‖ := by
      have h' := (A y).toContinuousLinearMap.le_opNorm ((A y).symm z)
      change ‖A y ((A y).symm z)‖ ≤ _ at h'
      rw [(A y).apply_symm_apply] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right (ha' y) (norm_nonneg _))
    have hw : 0 ≤ weight A y := abs_nonneg _
    unfold unitIntegrand
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw (kernel_nonneg _ _))]
    exact mul_le_mul (mul_le_mul (hJ y) (kernel_dilate hL zero_lt_one _ _ hz)
      (kernel_nonneg _ _) hC) (hM y) (norm_nonneg _)
      (mul_nonneg hC (mul_nonneg (pow_nonneg hpos.le _) (kernel_nonneg _ _)))
  have bound : ∀ᶠ p in U, ∀ᵐ z ∂volume, ‖H p z‖ ≤
      C * (L ^ Module.finrank ℝ E * kernel (L^2*1) z) * M :=
    Eventually.of_forall fun p => Eventually.of_forall fun z => hbd (p.1 - Real.sqrt p.2 • z) z
  have conv : ∀ᵐ z ∂volume, Tendsto (fun p => H p z) U (𝓝 (unitIntegrand A f x z)) := by
    refine Eventually.of_forall fun z => ?_
    have hφ : Continuous (fun p : E × ℝ => (p.1 - Real.sqrt p.2 • z,z)) :=
      (continuous_fst.sub (continuous_snd.sqrt.smul continuous_const)).prodMk continuous_const
    have hh := hc'.comp hφ
    have h : Continuous (fun p : E × ℝ => H p z) := hh
    have hz := h.continuousWithinAt (x := (x,0)) (s := univ ×ˢ Ioi (0:ℝ))
    simpa [ContinuousWithinAt,U,H] using hz
  have h := tendsto_integral_filter_of_dominated_convergence _ hm bound
    (((hk.const_mul (L ^ Module.finrank ℝ E)).const_mul C).mul_const M) conv
  have he : (∫ z, unitIntegrand A f x z) = f x := by
    unfold unitIntegrand
    rw [integral_smul_const,unit_mass,one_smul]
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (frozen_scale A f hp.2 p.1).symm

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
