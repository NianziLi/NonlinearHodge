import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatGaussianConvolution
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatGaussianMass
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.GCongr

/-!
# Gaussian scaling and the initial trace for the linear heat flow

The estimates allow arbitrary finite-dimensional Euclidean model spaces.
The spatial measure is the volume measure of the model inner product.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {ι : Type*} [Fintype ι]


variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ F] in
/-- Scale a Gaussian integral to unit time by an exact Haar change of variables. -/
theorem kernel_integral_scale {t : ℝ} (ht : 0 < t) (f : E → F) :
    (∫ x, kernel t x • f x) = ∫ z, kernel 1 z • f (Real.sqrt t • z) := by
  let R := Real.sqrt t
  have hR : 0 < R := Real.sqrt_pos.mpr ht
  let g := fun z => kernel (E := E) 1 z • f (R • z)
  have h (x : E) : kernel t x • f x =
      (R ^ Module.finrank ℝ E)⁻¹ • g (R⁻¹ • x) := by
    have hx := kernel_scale ht (R⁻¹ • x)
    change kernel t (R • R⁻¹ • x) = R⁻¹ ^ Module.finrank ℝ E * kernel 1 (R⁻¹ • x) at hx
    rw [smul_inv_smul₀ hR.ne',inv_pow] at hx
    unfold g
    rw [hx,smul_inv_smul₀ hR.ne',mul_smul]
  simp_rw [h]
  rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume g hR.le,
    inv_smul_smul₀ (pow_ne_zero _ hR.ne')]

def moment (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (n : ℕ) : ℝ :=
  ∫ x : E, ‖x‖ ^ n * kernel 1 x

lemma moment_nonneg (n : ℕ) : 0 ≤ moment E n :=
  integral_nonneg (fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (kernel_nonneg _ _))

theorem kernel_integral_moment (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ x : E, ‖x‖ ^ n * kernel t x) = (Real.sqrt t) ^ n * moment E n := by
  have h := kernel_integral_scale ht (fun x : E => ‖x‖ ^ n)
  simp only [smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow] at h
  calc
    _ = ∫ x : E, kernel t x * ‖x‖ ^ n := by
      apply integral_congr_ae; exact Eventually.of_forall (fun _ => mul_comm _ _)
    _ = ∫ z : E, kernel 1 z * (Real.sqrt t ^ n * ‖z‖ ^ n) := h
    _ = _ := by
      unfold moment
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by ring

omit [FiniteDimensional ℝ F] in
theorem evolve_unit_time {t : ℝ} (ht : 0 < t) (f : E → F) (x : E) :
    evolve f t x = ∫ z, kernel 1 z • f (x - Real.sqrt t • z) := by
  unfold evolve
  rw [← integral_sub_left_eq_self (fun y => kernel t (x-y) • f y) volume x]
  simp only [sub_sub_cancel]
  exact kernel_integral_scale ht (fun y => f (x-y))

/-- Joint initial trace, allowing the spatial point to move as t tends to zero. -/
theorem evolve_initial {f : E → F} (hf : Continuous f) (hc : HasCompactSupport f) (x : E) :
    Tendsto (fun p : E × ℝ => evolve f p.2 p.1)
      (𝓝[univ ×ˢ Ioi (0:ℝ)] (x,0)) (𝓝 (f x)) := by
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hf
  let L := 𝓝[univ ×ˢ Ioi (0:ℝ)] (x,0)
  let H := fun (p : E × ℝ) (z : E) => kernel 1 z • f (p.1 - Real.sqrt p.2 • z)
  have hk : Integrable (kernel 1 : E → ℝ) := kernel_integrable zero_lt_one
  have m : ∀ᶠ p in L, AEStronglyMeasurable (H p) volume := by
    refine Eventually.of_forall fun p => hk.aestronglyMeasurable.smul ?_
    exact (hf.comp (continuous_const.sub (continuous_const.smul continuous_id))).aestronglyMeasurable
  have bound : ∀ᶠ p in L, ∀ᵐ z ∂volume, ‖H p z‖ ≤ kernel 1 z * M := by
    refine Eventually.of_forall fun p => Eventually.of_forall fun z => ?_
    unfold H
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hM _) (kernel_nonneg _ _)
  have conv : ∀ᵐ z ∂volume, Tendsto (fun p => H p z) L (𝓝 (kernel 1 z • f x)) := by
    refine Eventually.of_forall fun z => ?_
    have hy : Continuous (fun p : E × ℝ => kernel 1 z • f (p.1 - Real.sqrt p.2 • z)) := by
      fun_prop
    have hz := hy.continuousWithinAt (x := (x,0)) (s := univ ×ˢ Ioi (0:ℝ))
    simpa [ContinuousWithinAt,L,H] using hz
  have h := tendsto_integral_filter_of_dominated_convergence _ m bound (hk.mul_const M) conv
  rw [integral_smul_const, kernel_mass zero_lt_one, one_smul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (evolve_unit_time hp.2 f p.1).symm

omit [FiniteDimensional ℝ F] in
theorem evolve_bound {f : E → F} {M t : ℝ} (hM : ∀ y, ‖f y‖ ≤ M)
    (ht : 0 < t) (x : E) : ‖evolve f t x‖ ≤ M := by
  rw [evolve_unit_time ht]
  have hk : Integrable (kernel 1 : E → ℝ) := kernel_integrable zero_lt_one
  refine (norm_integral_le_of_norm_le (hk.mul_const M) ?_).trans ?_
  · refine Eventually.of_forall fun z => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hM _) (kernel_nonneg _ _)
  · rw [integral_mul_const, kernel_mass zero_lt_one, one_mul]

/-- The L∞ to spatial derivative estimate with a fixed dimensional
constant, integrated directly against the first Gaussian moment. -/
theorem evolve_gradient {f : E → F} (hf : Continuous f) (hc : HasCompactSupport f)
    {M t : ℝ} (hM : ∀ y, ‖f y‖ ≤ M) (ht : 0 < t) (x : E) :
    ‖fderiv ℝ (evolve f t) x‖ ≤ moment E 1 * M / (2 * Real.sqrt t) := by
  have hM₀ := (norm_nonneg (f 0)).trans (hM 0)
  have hm := moment_nonneg (E := E) 1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [evolve_fderiv hf hc ht x v]
  have hi := ((kernel_moment (E := E) 1 ht).comp_sub_left x).const_mul (‖v‖ * M / (2*t))
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · refine Eventually.of_forall fun y => ?_
    have hkn := kernel_nonneg t (x-y)
    rw [kernel_deriv ht,norm_smul, Real.norm_eq_abs,abs_mul,abs_neg,abs_div,
      abs_of_nonneg hkn,abs_of_pos (show 0 < 2*t by positivity)]
    calc
      _ ≤ (‖x-y‖ * ‖v‖ / (2*t)) * kernel t (x-y) * M := by
        gcongr
        · exact abs_real_inner_le_norm _ _
        · exact hM _
      _ = _ := by ring
  · rw [integral_const_mul, integral_sub_left_eq_self
      (fun y : E => ‖y‖ ^ 1 * kernel t y) volume x, kernel_integral_moment 1 ht, pow_one]
    have hrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    apply le_of_eq
    field_simp
    rw [Real.sq_sqrt ht.le]

/-- Envelope for the error of coefficients frozen at the integration point. -/
def majorant (C t : ℝ) (z : E) : ℝ :=
  (‖z‖ ^ 3 / t ^ 2 + ‖z‖ / t) * kernel (C ^ 2 * t) z

def majorantMass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (C : ℝ) : ℝ :=
  C ^ 3 * moment E 3 + C * moment E 1

omit [MeasurableSpace E] [BorelSpace E] in
theorem majorant_nonneg (C : ℝ) {t : ℝ} (ht : 0 < t) (z : E) :
    0 ≤ majorant C t z := mul_nonneg (by positivity) (kernel_nonneg _ _)

theorem majorant_integral {C t : ℝ} (hC : 0 < C) (ht : 0 < t) :
    Integrable (majorant C t : E → ℝ) ∧
      (∫ z : E, majorant C t z) = majorantMass E C / Real.sqrt t := by
  have hs : 0 < C^2 * t := by positivity
  have h₁ := (kernel_moment (E := E) 1 hs).div_const t
  have h₃ := (kernel_moment (E := E) 3 hs).div_const (t^2)
  have he : (majorant C t : E → ℝ) = fun z =>
      ‖z‖ ^ 3 * kernel (C^2*t) z / t^2 + ‖z‖ ^ 1 * kernel (C^2*t) z / t := by
    funext z
    unfold majorant
    ring
  rw [he]
  refine ⟨h₃.add h₁,?_⟩
  rw [integral_add h₃ h₁, integral_div, integral_div, kernel_integral_moment 3 hs,
    kernel_integral_moment 1 hs, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC.le]
  have hr : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  unfold majorantMass
  field_simp
  ring_nf
  simp only [show (Real.sqrt t)^4 = t^2 by rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt ht.le],
    Real.sq_sqrt ht.le]
  ring
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
