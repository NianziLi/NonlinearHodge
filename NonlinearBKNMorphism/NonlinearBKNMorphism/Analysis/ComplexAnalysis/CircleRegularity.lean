import NonlinearBKNMorphism.Analysis.ComplexAnalysis.CircleInverse
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.PolarDerivative

/-!
# Regularity and the right inverse identity

The fixed polar domain allows differentiation under the integral.
The support bound then removes the outer circle term in the polar
derivative formula.
-/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault

open MeasureTheory Set Complex Filter Circle
open scoped Topology BoundedContinuousFunction ContDiff

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [CompleteSpace B]

omit [CompleteSpace B] in
private theorem kernel_smooth {a : ℂ → B} {n : ℕ∞ω} (ha : ContDiff ℝ n a) :
    ContDiff ℝ n (Function.uncurry (kernel a)) := by
  change ContDiff ℝ n (fun z : ℂ × ℝ × ℝ => weight z.2 • a (z.1 - offset z.2))
  have hp : ContDiff ℝ n (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  unfold weight offset
  fun_prop

omit [CompleteSpace B] in
/-- Smoothness is preserved without a support restriction. -/
theorem circleValue_smooth {a : ℂ → B} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (circleValue a) := by
  have hi : ContDiffOn ℝ ∞ (fun z => ∫ p in box, kernel a z p ∂area) univ :=
    ContDiffOn.parametric_integral (n := ⊤) (f := kernel a) isOpen_univ
      Circle.compact (Subset.refl _) (kernel_smooth ha).contDiffOn
      (Circle.compact.measure_lt_top (μ := volume.prod volume)).ne
  rw [show circleValue a = _ from funext (value_eq ha.continuous)]
  exact (contDiffOn_univ.mp hi).const_smul _

omit [CompleteSpace B] in
/-- Differentiation commutes with the polar Cauchy transform, even for
unbounded continuously differentiable inputs. -/
theorem circleValue_fderiv {a : ℂ → B} (ha : ContDiff ℝ 1 a) (z : ℂ) :
    fderiv ℝ (circleValue a) z = circleValue (fderiv ℝ a) z := by
  have hi := hasFDerivAt_integral_of_contDiffOn (x₀ := z) (f := kernel a)
    (s := box) (μ := area) univ_mem Circle.compact
    (Circle.compact.measure_lt_top (μ := volume.prod volume)).ne (Subset.refl _)
    (kernel_smooth ha).contDiffOn
  rw [show circleValue a = _ from funext (value_eq ha.continuous),
    value_eq (ha.continuous_fderiv one_ne_zero)]
  have he := (hi.const_smul (Real.pi : ℝ)⁻¹).fderiv
  refine he.trans (congrArg ((Real.pi : ℝ)⁻¹ • ·) ?_)
  apply setIntegral_congr_fun Circle.compact.measurableSet
  intro p _
  have h : HasFDerivAt (fun w : ℂ => w - offset p) (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).sub_const _
  exact ((((ha.differentiable one_ne_zero) _).hasFDerivAt.comp z h).const_smul (weight p)).fderiv

/-- Evaluation of the complex-antilinear part, without the factor one half. -/
private def testBar (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] :
    (ℂ →L[ℝ] B) →L[ℝ] B :=
  ContinuousLinearMap.apply ℝ B 1 + I • ContinuousLinearMap.apply ℝ B I

private theorem testBar_value {A : ℂ → ℂ →L[ℝ] B} (ha : Continuous A) (z : ℂ) :
    testBar B (circleValue A z) = circleValue (fun x => A x 1 + I • A x I) z := by
  have hb : Continuous (fun x => A x 1 + I • A x I) :=
    (testBar B).continuous.comp ha
  rw [value_eq ha, value_eq hb, map_smul, ← (testBar B).integral_comp_comm (integrable A ha z)]
  apply congrArg ((Real.pi : ℝ)⁻¹ • ·)
  apply setIntegral_congr_fun Circle.compact.measurableSet
  intro p _
  let D := A (z - offset p)
  change weight p • D 1 + I • weight p • D I = weight p • (D 1 + I • D I)
  rw [smul_add, smul_comm I (weight p)]

theorem circleInverse_smooth (a : ℂ →ᵇ B) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (circleInverse B a) :=
  circleValue_smooth ha

/-- The Cauchy transform solves the one-dimensional Dolbeault equation
on the unit disk for smooth inputs supported in the closed disk of
radius two. -/
theorem circleInverse_bar (a : ℂ →ᵇ B) (ha : ContDiff ℝ ∞ a)
    (hs : tsupport a ⊆ Metric.closedBall 0 2) {z : ℂ} (hz : ‖z‖ < 1) :
    (2 : ℝ)⁻¹ • (fderiv ℝ (circleInverse B a) z 1 +
      I • fderiv ℝ (circleInverse B a) z I) = a z := by
  change (2 : ℝ)⁻¹ • testBar B (fderiv ℝ (circleValue a) z) = a z
  rw [circleValue_fderiv (ha.of_le (by simp)), testBar_value (ha.continuous_fderiv (by simp))]
  exact (congrArg ((2 : ℝ)⁻¹ • ·) (polar_derivative a ha hs hz)).trans
    (inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0) _)

end NonlinearBKNMorphism.Dolbeault
