import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# §5.37 – Fubini–Study volume in affine coordinates

In the Gaussian integral in k+1 complex variables write y = a z.
The real Jacobian is |a|^(2k). Integrating out the complex variable a
gives the density k! / (π^k (1+‖z‖²)^(k+1)) on the affine chart.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Projective537.Affine

open MeasureTheory Set
open scoped ENNReal

abbrev Model (k : ℕ) := EuclideanSpace ℂ (Fin k)
abbrev Ambient (k : ℕ) := WithLp 2 (ℂ × Model k)

variable {k : ℕ}

def density (z : Model k) : ℝ :=
  k.factorial / (Real.pi ^ k * (1 + ‖z‖^2) ^ (k+1))

theorem density_pos (z : Model k) : 0 < density z := by unfold density; positivity

theorem density_continuous : Continuous (density (k := k)) := by
  unfold density
  fun_prop (disch := intros; positivity)

def weight (x : Ambient k) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-‖x‖^2))

theorem measurable_weight : Measurable (weight (k := k)) := by unfold weight; fun_prop

def radial (k : ℕ) (t : ℝ) (a : ℂ) : ℝ :=
  ‖a‖ ^ (2*k) * Real.exp (-t * ‖a‖^2)

theorem radial_nonneg (k : ℕ) (t : ℝ) (a : ℂ) : 0 ≤ radial k t a := by
  unfold radial; positivity

theorem radial_integral (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ a, radial k t a = Real.pi * k.factorial / t^(k+1) := by
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow
    (p := 2) (q := ((2*k : ℕ) : ℝ)) (by norm_num) (lt_of_lt_of_le (by norm_num : (-2:ℝ) < 0) (by positivity)) ht
  have he : (((2*k : ℕ) : ℝ) + 2) / 2 = k + 1 := by push_cast; ring
  rw [neg_div, he, Real.rpow_neg ht.le, Real.Gamma_nat_eq_factorial,
    ← Nat.cast_one (R := ℝ), ← Nat.cast_add, Real.rpow_natCast] at h
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  unfold radial
  rw [h]
  ring

theorem radial_lintegral (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫⁻ a, ENNReal.ofReal (radial k t a)) =
      ENNReal.ofReal (Real.pi * k.factorial / t^(k+1)) := by
  have hi : Integrable (radial k t) := Integrable.of_integral_ne_zero (by
    rw [radial_integral k ht]; positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (radial_nonneg k t)),
    radial_integral k ht]

theorem complex_dimension : Module.finrank ℝ ℂ = 2 := by
  rw [Module.finrank_eq_card_basis Complex.orthonormalBasisOneI.toBasis]
  simp

theorem model_dimension (k : ℕ) : Module.finrank ℝ (Model k) = 2*k := by
  rw [← Module.finrank_mul_finrank ℝ ℂ]
  simp [Model, complex_dimension]

theorem ambient_dimension (k : ℕ) : Module.finrank ℝ (Ambient k) = 2*(k+1) := by
  rw [(WithLp.linearEquiv 2 ℝ (ℂ × Model k)).finrank_eq, Module.finrank_prod, model_dimension, complex_dimension]
  ring

theorem weight_lintegral (k : ℕ) :
    (∫⁻ x : Ambient k, weight x) = ENNReal.ofReal (Real.pi ^ (k+1)) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Ambient k) (b := 1) one_pos
  rw [ambient_dimension, show ((2*(k+1) : ℕ) : ℝ) / 2 = ((k+1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, div_one] at h
  simp only [neg_one_mul] at h
  have hi : Integrable (fun x : Ambient k => Real.exp (-‖x‖^2)) :=
    Integrable.of_integral_ne_zero (by rw [h]; positivity)
  unfold weight
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
    (fun x => (Real.exp_pos _).le)), h]

/-- Real Jacobian of complex scalar multiplication derived by factoring
out the unitary phase. -/
theorem scalar_lintegral (a : ℂ) (ha : a ≠ 0)
    (g : Model k → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ v, g v) = ∫⁻ z, ENNReal.ofReal (‖a‖ ^ (2*k)) * g (a • z) := by
  let r := ‖a‖
  have hr : 0 < r := norm_pos_iff.mpr ha
  let b : ℂ := a / (r : ℂ)
  have hb : ‖b‖ = 1 := by
    unfold b
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
      div_self hr.ne']
  have hb₀ : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero)
  let U : Model k ≃ₗᵢ[ℝ] Model k :=
    ⟨(LinearEquiv.smulOfNeZero ℂ (Model k) b hb₀).restrictScalars ℝ, fun z => by
      change ‖b • z‖ = ‖z‖
      rw [norm_smul, hb, one_mul]⟩
  have he (z : Model k) : a • z = U (r • z) := by
    change a • z = b • (r • z)
    rw [← Complex.coe_smul, smul_smul, div_mul_cancel₀ a (by exact_mod_cast hr.ne')]
  simp_rw [he]
  have hm : Measurable (fun z : Model k => r • z) := by fun_prop
  have hf : Measurable (g ∘ U) := hg.comp U.continuous.measurable
  have hf₁ : Measurable (fun z : Model k => g (U (r • z))) := hf.comp hm
  rw [lintegral_const_mul _ hf₁]
  change _ = _ * ∫⁻ z, (g ∘ U) (r • z)
  rw [← lintegral_map hf hm, Measure.map_addHaar_smul _ hr.ne', model_dimension,
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  exact (U.measurePreserving.lintegral_comp hg).symm

def representative (z : Model k) : Ambient k := WithLp.toLp 2 ((1 : ℂ), z)

theorem representative_ne_zero (z : Model k) : representative z ≠ 0 := by
  intro h
  have e := congrArg WithLp.fst h
  exact one_ne_zero (α := ℂ) e

theorem continuous_representative : Continuous (representative (k := k)) := by
  unfold representative
  fun_prop

def frameIntegral (φ : Ambient k → ℝ≥0∞) (a : ℂ) (z : Model k) : ℝ≥0∞ :=
  ENNReal.ofReal (radial k (1 + ‖z‖^2) a) * φ (representative z)

theorem frameIntegral_measurable {φ : Ambient k → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable (Function.uncurry (frameIntegral φ)) := by
  unfold Function.uncurry frameIntegral
  exact (by unfold radial; fun_prop : Measurable (fun p : ℂ × Model k =>
    ENNReal.ofReal (radial k (1 + ‖p.2‖^2) p.1))).mul
    (hφ.comp (continuous_representative.comp continuous_snd).measurable)

theorem scalar_fiber {φ : Ambient k → ℝ≥0∞} (hφ : Measurable φ)
    (hscale : ∀ a : ℂ, a ≠ 0 → ∀ z, φ (a • representative z) = φ (representative z))
    {a : ℂ} (ha : a ≠ 0) :
    (∫⁻ y : Model k, weight (WithLp.toLp 2 (a,y)) * φ (WithLp.toLp 2 (a,y))) =
      ∫⁻ z, frameIntegral φ a z := by
  have hm : Measurable (fun y : Model k => WithLp.toLp 2 (a,y)) := by fun_prop
  refine (scalar_lintegral a ha _ ((measurable_weight.comp hm).mul (hφ.comp hm))).trans ?_
  apply lintegral_congr
  intro z
  have he : WithLp.toLp 2 (a,a • z) = a • representative z := by
    apply WithLp.ofLp_injective 2
    change (a,a • z) = (a * 1,a • z)
    rw [mul_one]
  change ENNReal.ofReal (‖a‖^(2*k)) * (weight (WithLp.toLp 2 (a,a • z)) * φ (WithLp.toLp 2 (a,a • z))) = _
  rw [he, hscale a ha z, ← mul_assoc]
  unfold weight frameIntegral radial
  rw [norm_smul, mul_pow, WithLp.prod_norm_sq_eq_of_L2 (representative z),
    show (representative z).fst = 1 from rfl, show (representative z).snd = z from rfl,
    norm_one, one_pow, ← ENNReal.ofReal_mul (by positivity)]
  ring_nf

theorem gaussian_homogeneous {φ : Ambient k → ℝ≥0∞} (hφ : Measurable φ)
    (hscale : ∀ a : ℂ, a ≠ 0 → ∀ z, φ (a • representative z) = φ (representative z)) :
    (∫⁻ x, weight x * φ x) =
      ENNReal.ofReal (Real.pi ^ (k+1)) *
        ∫⁻ z, ENNReal.ofReal (density z) * φ (representative z) := by
  let g := fun p : ℂ × Model k => weight (WithLp.toLp 2 p) * φ (WithLp.toLp 2 p)
  have hg : Measurable g := (measurable_weight.mul hφ).comp
    (WithLp.volume_preserving_toLp ℂ (Model k)).measurable
  have hswap : (∫⁻ x, weight x * φ x) = ∫⁻ z, ∫⁻ a, frameIntegral φ a z := by
    have hp := (WithLp.volume_preserving_toLp ℂ (Model k)).lintegral_comp
      (measurable_weight.mul hφ)
    change (∫⁻ p, g p) = ∫⁻ x, weight x * φ x at hp
    rw [Measure.volume_eq_prod, lintegral_prod g hg.aemeasurable] at hp
    rw [← hp, ← lintegral_lintegral_swap (frameIntegral_measurable hφ).aemeasurable]
    apply lintegral_congr_ae
    have hn : ∀ᵐ a : ℂ, a ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hn] with a ha
    exact scalar_fiber hφ hscale ha
  rw [hswap, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  unfold frameIntegral
  rw [lintegral_mul_const _ (by unfold radial; fun_prop),
    radial_lintegral k (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  unfold density
  field_simp
  ring

def affineVolume (k : ℕ) : Measure (Model k) :=
  volume.withDensity (fun z => ENNReal.ofReal (density z))

theorem lintegral_affineVolume (f : Model k → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂affineVolume k) = ∫⁻ z, ENNReal.ofReal (density z) * f z :=
  lintegral_withDensity_eq_lintegral_mul _ density_continuous.measurable.ennreal_ofReal hf

theorem gaussian_const_ne (k : ℕ) :
    ENNReal.ofReal (Real.pi ^ (k+1)) ≠ 0 :=
  ENNReal.ofReal_ne_zero_iff.mpr (by positivity)

instance (k : ℕ) : IsProbabilityMeasure (affineVolume k) := by
  have e := gaussian_homogeneous (k := k) (φ := fun _ => 1) measurable_const
    (fun _ _ _ => rfl)
  simp only [mul_one, weight_lintegral] at e
  have h : (∫⁻ z : Model k, ENNReal.ofReal (density z)) = 1 := by
    apply ENNReal.mul_right_inj (gaussian_const_ne k) ENNReal.ofReal_ne_top |>.mp
    rw [mul_one]
    exact e.symm
  constructor
  rw [affineVolume, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact h

end NonlinearBKNMorphism.Subbundles.Projective537.Affine
