import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Reproduction by a radial mollifier from circle means on complex lines -/

noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory Set Complex
open scoped Topology Convolution

namespace NonlinearHodge.PaperGeometry.MultiComplexRegularity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Scalar rotation of a complex Euclidean space as a real isometry. -/
def rotation (t : ℝ) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := (LinearEquiv.smulOfNeZero ℂ (M := E) (Complex.exp ((t : ℂ) * I))
    (Complex.exp_ne_zero _)).restrictScalars ℝ
  norm_map' w := by
    change ‖Complex.exp ((t : ℂ) * I) • w‖ = _
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

local notation "rot" t => Complex.exp (((t : ℝ) : ℂ) * I)

omit [CompleteSpace F] in
theorem integral_rotate (t : ℝ) (h : E → F) :
    (∫ w : E, h ((rot t) • w)) = ∫ w, h w :=
  (rotation (E := E) t).measurePreserving.integral_comp
    (rotation (E := E) t).toHomeomorph.measurableEmbedding h

/-- A radial kernel with integral one reproduces a function at x as soon
as its restrictions to lines satisfy the circle mean identity on the support. -/
theorem radial_reproduce (κ : E → ℝ) (g : E → F) (x : E)
    (hκ : Continuous κ) (compact : HasCompactSupport κ)
    (radial : ∀ u v : E, ‖u‖ = ‖v‖ → κ u = κ v) (unit : (∫ w, κ w) = 1)
    (hg : Continuous g)
    (means : ∀ w : E, κ w ≠ 0 →
      (∫ t : ℝ in (0)..2 * Real.pi, g (x - (rot t) • w)) = (2 * Real.pi) • g x) :
    (∫ w, κ w • g (x - w)) = g x := by
  let T := 2 * Real.pi
  let K := tsupport κ
  let A (t : ℝ) (w : E) := κ w • g (x - (rot t) • w)
  have hT : 0 < T := by positivity
  have cA : Continuous (Function.uncurry A) := by
    dsimp [Function.uncurry, A]
    fun_prop
  have intl : Integrable (Function.uncurry A)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact (cA.continuousOn.integrableOn_compact (isCompact_Icc.prod compact)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self (Subset.rfl))
  have zeroOff (w : E) (hw : w ∉ K) : κ w = 0 :=
    not_ne_iff.mp (fun h => hw (subset_tsupport κ h))
  let m := ∫ w, κ w • g (x - w)
  have hleft (t : ℝ) : (∫ w in K, A t w) = m := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by
      simp [A, zeroOff w hw])]
    have same (w : E) : κ ((rot t) • w) = κ w :=
      radial _ _ ((rotation (E := E) t).norm_map w)
    exact (integral_congr_ae (Filter.Eventually.of_forall (fun w => by
      change κ w • g (x - (rot t) • w) = κ ((rot t) • w) • g (x - (rot t) • w)
      rw [same]))).trans (integral_rotate t (fun w => κ w • g (x - w)))
  have hright (w : E) : (∫ t in Ioc 0 T, A t w) = T • (κ w • g x) := by
    rw [← intervalIntegral.integral_of_le hT.le]
    by_cases hw : κ w = 0
    · simp [A, hw]
    · change (∫ t : ℝ in (0)..T, κ w • g (x - (rot t) • w)) = _
      rw [intervalIntegral.integral_smul, means w hw, smul_comm]
  have swap := integral_integral_swap intl
  simp only [hleft, hright] at swap
  rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_const, sub_zero,
    integral_smul, setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by
      simp [zeroOff w hw]), integral_smul_const, unit, one_smul] at swap
  exact (smul_right_injective F hT.ne') swap

end NonlinearHodge.PaperGeometry.MultiComplexRegularity
