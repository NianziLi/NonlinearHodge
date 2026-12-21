import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.BoundedTranslation

/-!
# A bounded one-variable Cauchy transform

The kernel is integrated in polar coordinates over the disk of radius
four. The radial Jacobian cancels the singular factor. Translations of
the input and continuous linear maps of the values commute with the
resulting bounded operator.
-/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault

open MeasureTheory Set Complex Filter
open scoped Topology BoundedContinuousFunction ContDiff

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [CompleteSpace B]

/-- The polar integral with fixed truncation radius four. -/
def circleValue (a : ℂ → B) (z : ℂ) : B :=
  (Real.pi : ℝ)⁻¹ • ∫ r in (0 : ℝ)..4, ∫ θ in (0 : ℝ)..2 * Real.pi,
    Complex.exp (-(θ : ℂ) * I) • a (z - (r : ℂ) * Complex.exp ((θ : ℂ) * I))

namespace Circle

def box := Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) (2 * Real.pi)

theorem compact : IsCompact box := isCompact_Icc.prod isCompact_Icc

def area : Measure (ℝ × ℝ) := volume.prod volume

theorem area_box : area.real box = 8 * Real.pi := by
  unfold area box
  rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  change volume.real (Icc (0 : ℝ) 4) * volume.real (Icc (0 : ℝ) (2 * Real.pi)) = _
  rw [Real.volume_real_Icc, Real.volume_real_Icc, sub_zero, sub_zero,
    max_eq_left (by norm_num : (0 : ℝ) ≤ 4), max_eq_left (by positivity)]
  ring

instance : IsFiniteMeasure (area.restrict box) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact compact.measure_lt_top (μ := volume.prod volume)⟩

def weight (p : ℝ × ℝ) : ℂ := Complex.exp (-(p.2 : ℂ) * I)
def offset (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)
def kernel (a : ℂ → B) (z : ℂ) (p : ℝ × ℝ) := weight p • a (z - offset p)

theorem weight_norm (p : ℝ × ℝ) : ‖weight p‖ = 1 := by
  simpa only [weight, Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-p.2)

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [CompleteSpace B] in
theorem continuous (a : ℂ → B) (ha : Continuous a) (z : ℂ) : Continuous (kernel a z) := by
  unfold kernel weight offset
  fun_prop

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [CompleteSpace B] in
theorem integrable (a : ℂ → B) (ha : Continuous a) (z : ℂ) :
    IntegrableOn (kernel a z) box area := by
  unfold area
  exact (continuous a ha z).continuousOn.integrableOn_compact compact

omit [IsScalarTower ℝ ℂ B] [CompleteSpace B] in
theorem value_eq {a : ℂ → B} (ha : Continuous a) (z : ℂ) :
    circleValue a z = (Real.pi : ℝ)⁻¹ • ∫ p in box, kernel a z p ∂area := by
  have hi : Integrable (kernel a z) ((volume.restrict (Icc (0 : ℝ) 4)).prod
      (volume.restrict (Icc (0 : ℝ) (2 * Real.pi)))) := by
    rw [Measure.prod_restrict]
    exact integrable a ha z
  have he := (integral_prod _ hi).symm
  rw [Measure.prod_restrict] at he
  simp only [circleValue, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4),
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    ← integral_Icc_eq_integral_Ioc]
  exact congrArg ((Real.pi : ℝ)⁻¹ • ·) he

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [CompleteSpace B] in
theorem kernel_le (a : ℂ →ᵇ B) (z : ℂ) (p : ℝ × ℝ) : ‖kernel a z p‖ ≤ ‖a‖ := by
  rw [kernel, norm_smul, weight_norm, one_mul]
  exact a.norm_coe_le_norm _

end Circle

open Circle

omit [IsScalarTower ℝ ℂ B] [CompleteSpace B] in
theorem circleValue_continuous (a : ℂ →ᵇ B) : Continuous (circleValue a) := by
  have h : Continuous (fun z => ∫ p in box, kernel a z p ∂area) := by
    apply continuous_of_dominated (F := kernel a) (bound := fun _ => ‖a‖)
    · exact fun z => (Circle.continuous a a.continuous z).aestronglyMeasurable
    · exact fun z => Eventually.of_forall fun p => kernel_le a z p
    · exact integrable_const _
    · apply Eventually.of_forall
      intro p
      exact continuous_const.smul (a.continuous.comp (continuous_id.sub continuous_const))
  rw [show circleValue a = _ from funext (value_eq a.continuous)]
  exact continuous_const.smul h

omit [IsScalarTower ℝ ℂ B] [CompleteSpace B] in
theorem circleValue_norm_le (a : ℂ →ᵇ B) (z : ℂ) : ‖circleValue a z‖ ≤ 8 * ‖a‖ := by
  rw [value_eq a.continuous, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ Real.pi⁻¹)]
  have h : ‖∫ p in box, kernel a z p ∂area‖ ≤ ∫ _p in box, ‖a‖ ∂area :=
    norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall (kernel_le a z))
  rw [setIntegral_const, area_box, smul_eq_mul] at h
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr Real.pi_pos.le)).trans_eq
    (by field_simp)

private def circleMap (a : ℂ →ᵇ B) : ℂ →ᵇ B :=
  BoundedContinuousFunction.ofNormedAddCommGroup (circleValue a)
    (circleValue_continuous a) (8 * ‖a‖) (circleValue_norm_le a)

omit [IsScalarTower ℝ ℂ B] [CompleteSpace B] in
private theorem circleMap_norm_le (a : ℂ →ᵇ B) : ‖circleMap a‖ ≤ 8 * ‖a‖ :=
  BoundedContinuousFunction.norm_le_of_nonempty.mpr (circleValue_norm_le a)

private def circleLinear : (ℂ →ᵇ B) →ₗ[ℂ] (ℂ →ᵇ B) where
  toFun := circleMap
  map_add' a b := by
    apply BoundedContinuousFunction.ext
    intro z
    change circleValue (a + b : ℂ →ᵇ B) z = circleValue a z + circleValue b z
    rw [value_eq (a + b).continuous, value_eq a.continuous, value_eq b.continuous,
      ← smul_add, ← integral_add (integrable _ a.continuous z) (integrable _ b.continuous z)]
    simp only [kernel, add_apply, smul_add]
  map_smul' c a := by
    apply BoundedContinuousFunction.ext
    intro z
    change circleValue (c • a : ℂ →ᵇ B) z = c • circleValue a z
    rw [value_eq (c • a).continuous, value_eq a.continuous, smul_comm c,
      ← integral_smul c]
    simp only [kernel, smul_apply, smul_comm c]

/-- Bounded complex-linear Cauchy transform on the plane. -/
def circleInverse (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [CompleteSpace B] : (ℂ →ᵇ B) →L[ℂ] (ℂ →ᵇ B) :=
  circleLinear.mkContinuous 8 circleMap_norm_le

theorem circleInverse_apply (a : ℂ →ᵇ B) (z : ℂ) :
    circleInverse B a z = circleValue a z := rfl

theorem norm_circleInverse_le (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [CompleteSpace B] : ‖circleInverse B‖ ≤ 8 :=
  (circleInverse B).opNorm_le_bound (by norm_num) circleMap_norm_le

theorem circleInverse_translate (h : ℂ) (a : ℂ →ᵇ B) :
    circleInverse B (translateBounded h a) = translateBounded h (circleInverse B a) := by
  apply BoundedContinuousFunction.ext
  intro z
  simp only [translateBounded_apply, circleInverse_apply, circleValue, sub_add_eq_add_sub]

variable {B' : Type*} [NormedAddCommGroup B'] [NormedSpace ℝ B'] [NormedSpace ℂ B']
    [IsScalarTower ℝ ℂ B'] [CompleteSpace B']

theorem circleInverse_comp (L : B →L[ℂ] B') (a : ℂ →ᵇ B) :
    circleInverse B' (L.compLeftContinuousBounded ℂ a) =
      L.compLeftContinuousBounded ℂ (circleInverse B a) := by
  apply BoundedContinuousFunction.ext
  intro z
  rw [circleInverse_apply, ContinuousLinearMap.compLeftContinuousBounded_apply,
    circleInverse_apply, value_eq (L.compLeftContinuousBounded ℂ a).continuous,
    value_eq a.continuous, L.map_smul_of_tower, ← L.integral_comp_comm (integrable _ a.continuous z)]
  simp only [kernel, ContinuousLinearMap.compLeftContinuousBounded_apply, map_smul]

end NonlinearBKNMorphism.Dolbeault
