import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-!
# The Chern form of a Hermitian line metric in a holomorphic frame

For the logarithm of the squared frame norm, the connection coefficient is
the complex-linear part of the real differential. A holomorphic change of
frame adds its logarithmic derivative. This calculation does not require
choosing a branch of the complex logarithm.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E]

private def linearPart : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℂ] ℂ) :=
  (2 : ℝ)⁻¹ • (StrongDual.extendRCLikeL (𝕜 := ℂ) (F := E)).toContinuousLinearMap

private theorem linearPart_apply (A : E →L[ℝ] ℝ) (v : E) :
    linearPart A v = ((A v : ℂ) - Complex.I * (A (Complex.I • v) : ℂ)) / 2 := by
  change (2 : ℝ)⁻¹ • ((A v : ℂ) - Complex.I * (A (Complex.I • v) : ℂ)) = _
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, div_eq_mul_inv, mul_comm]

private theorem linearPart_re (A : E →L[ℝ] ℝ) (v : E) :
    (linearPart A v).re = A v / 2 := by
  rw [linearPart_apply]
  simp

/-- The local Chern connection coefficient for a logarithmic metric. -/
def lineForm (φ : E → ℝ) (x : E) : E →L[ℂ] ℂ :=
  linearPart (fderiv ℝ φ x)

theorem lineForm_apply (φ : E → ℝ) (x v : E) :
    lineForm φ x v =
      ((fderiv ℝ φ x v : ℂ) - Complex.I * (fderiv ℝ φ x (Complex.I • v) : ℂ)) / 2 :=
  linearPart_apply _ _

theorem lineForm_re (φ : E → ℝ) (x v : E) :
    (lineForm φ x v).re = fderiv ℝ φ x v / 2 :=
  linearPart_re _ _

theorem lineForm_im (φ : E → ℝ) (x v : E) :
    (lineForm φ x v).im = -(fderiv ℝ φ x (Complex.I • v) / 2) := by
  rw [← lineForm_re, map_smul, smul_eq_mul, Complex.I_mul_re, neg_neg]

/-- The logarithmic term is computed by differentiating the real squared norm. -/
theorem lineForm_change {φ ψ : E → ℝ} {g : E → ℂ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hg : DifferentiableAt ℂ g x) (hne : g x ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, ψ y = φ y + Real.log (‖g y‖ ^ 2)) (v : E) :
    lineForm ψ x v = lineForm φ x v + fderiv ℂ g x v / g x := by
  have hn : ‖g x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hne)
  have hd := ((hg.hasFDerivAt.restrictScalars ℝ).norm_sq).log hn
  have he := (hφ.hasFDerivAt.add hd).congr_of_eventuallyEq
    (show ψ =ᶠ[𝓝 x] (fun y => φ y + Real.log (‖g y‖ ^ 2)) from h)
  have hf (w : E) : fderiv ℝ ψ x w =
      fderiv ℝ φ x w + 2 * (fderiv ℂ g x w / g x).re := by
    rw [he.fderiv]
    have e : (fderiv ℂ g x).restrictScalars ℝ w = fderiv ℂ g x w := rfl
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, e, innerSL_apply_apply,
      Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.div_re,
      Complex.normSq_eq_norm_sq, smul_eq_mul, two_smul]
    ring
  apply Complex.ext
  · rw [Complex.add_re, lineForm_re, lineForm_re, hf]
    ring
  · rw [Complex.add_im, lineForm_im, lineForm_im, hf, map_smul (fderiv ℂ g x),
      smul_eq_mul, mul_div_assoc,
      Complex.I_mul_re]
    ring

private theorem lineForm_fderiv {φ : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 2 φ x) :
    HasFDerivAt (lineForm φ) (linearPart.comp (fderiv ℝ (fderiv ℝ φ) x)) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (le_refl 2)).differentiableAt_one
  exact linearPart.hasFDerivAt.comp x hd.hasFDerivAt

theorem lineForm_diff {φ : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (lineForm φ) x :=
  (lineForm_fderiv hφ).differentiableAt

/-- The real part is exact, so the curvature coefficient is purely imaginary. -/
theorem lineForm_closed_re {φ : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 2 φ x) (v w : E) :
    (fderiv ℝ (lineForm φ) x v w - fderiv ℝ (lineForm φ) x w v).re = 0 := by
  rw [(lineForm_fderiv hφ).fderiv, Complex.sub_re, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, linearPart_re, linearPart_re,
    hφ.isSymmSndFDerivAt (by simp) v w, sub_self]

end NonlinearBKNMorphism.ProjectiveMonodromy
