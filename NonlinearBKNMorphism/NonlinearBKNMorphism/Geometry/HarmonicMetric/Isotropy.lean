module

public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The isotropy action and the adjoint of the linearized Higgs field

Use fiberwise holomorphic coordinates unitary **at the point of evaluation**.
The real Riemannian metric is allowed to vary away from that point.
A real tangent vector is represented by its complex coordinate velocity.
Consequently the Lie bracket is taken over ℝ and the derivative of the
holomorphic coefficient of a vector field is taken over ℂ.
-/

@[expose] public section
noncomputable section

open scoped InnerProduct ComplexConjugate
open ContinuousLinearMap VectorField

namespace NonlinearBKNMorphism.HarmonicMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {p : E} {W X Y : E → E} {g : E → E → E → ℝ}

/-- Lie derivative on the constant extensions of two real tangent vectors. -/
def metricLie (g : E → E → E → ℝ) (W : E → E) (p u v : E) : ℝ :=
  fderiv ℝ (fun q => g q u v) p (W p) -
  g p (lieBracket ℝ W (fun _ => u) p) v -
  g p u (lieBracket ℝ W (fun _ => v) p)

/-- Local formula for the covariant derivative in a holomorphic frame.
The two slots of the Christoffel tensor are direction and field value. -/
def linearization (A : E →L[ℂ] E →L[ℂ] E) (W : E → E) (p : E) : E →L[ℂ] E :=
  fderiv ℂ W p + A.flip (W p)

/-- At a zero, this is the vertical first derivative for every choice
of connection, in particular the fiberwise Chern connection. -/
theorem linearization_at_zero (A : E →L[ℂ] E →L[ℂ] E) (hz : W p = 0) :
    linearization A W p = fderiv ℂ W p := by
  simp [linearization, hz]

lemma real_skew (hg : ∀ u v, g p u v = (inner ℂ u v).re)
    (hW : DifferentiableAt ℂ W p) (hz : W p = 0)
    (hK : ∀ u v, metricLie g W p u v = 0) (u v : E) :
    (inner ℂ (fderiv ℂ W p u) v + inner ℂ u (fderiv ℂ W p v)).re = 0 := by
  have h := hK u v
  simp only [metricLie, lieBracket, hz, map_zero, zero_sub, hg,
    hW.fderiv_restrictScalars ℝ, inner_neg_left,
    inner_neg_right, Complex.neg_re, sub_neg_eq_add, zero_add] at h
  exact h

variable [CompleteSpace E]

/-- The isotropy lemma. The imaginary part follows by testing the real
Killing equation on the pair of vectors `(u, I • v)`. -/
theorem isotropy_skew (hg : ∀ u v, g p u v = (inner ℂ u v).re)
    (hW : DifferentiableAt ℂ W p) (hz : W p = 0)
    (hK : ∀ u v, metricLie g W p u v = 0) :
    (fderiv ℂ W p)† = -fderiv ℂ W p := by
  symm
  apply (eq_adjoint_iff _ _).mpr
  intro u v
  rw [neg_apply, inner_neg_left, neg_eq_iff_add_eq_zero]
  have h := real_skew hg hW hz hK u (Complex.I • v)
  rw [map_smul, inner_smul_right, inner_smul_right, ← mul_add,
    Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    neg_eq_zero] at h
  exact Complex.ext (real_skew hg hW hz hK u v) h

theorem isotropy_skew_covariant (A : E →L[ℂ] E →L[ℂ] E)
    (hg : ∀ u v, g p u v = (inner ℂ u v).re)
    (hW : DifferentiableAt ℂ W p) (hz : W p = 0)
    (hK : ∀ u v, metricLie g W p u v = 0) :
    linearization A W p = fderiv ℂ W p ∧
    (linearization A W p)† = -linearization A W p := by
  rw [linearization_at_zero A hz]
  exact ⟨rfl, isotropy_skew hg hW hz hK⟩

/-- Real-form decomposition of θ and its conjugate. -/
def theta (X Y : E → E) := X + Complex.I • Y
def thetaBar (X Y : E → E) := -X + Complex.I • Y

omit [CompleteSpace E] in
lemma real_parts_zero (ht : theta X Y p = 0) (hb : thetaBar X Y p = 0) :
    X p = 0 ∧ Y p = 0 := by
  change X p + Complex.I • Y p = 0 at ht
  change -X p + Complex.I • Y p = 0 at hb
  have h1 : X p = -X p := add_right_cancel (ht.trans hb.symm)
  have hz : X p = 0 := by
    have h2 : (2:ℂ) • X p = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr h1
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hz, zero_add] at ht
  exact ⟨hz, (smul_eq_zero.mp ht).resolve_left Complex.I_ne_zero⟩

theorem conj_adjoint (hg : ∀ u v, g p u v = (inner ℂ u v).re)
    (hX : DifferentiableAt ℂ X p) (hY : DifferentiableAt ℂ Y p)
    (hKX : ∀ u v, metricLie g X p u v = 0)
    (hKY : ∀ u v, metricLie g Y p u v = 0)
    (ht : theta X Y p = 0) (hb : thetaBar X Y p = 0) :
    fderiv ℂ (thetaBar X Y) p = (fderiv ℂ (theta X Y) p)† := by
  obtain ⟨hx, hy⟩ := real_parts_zero ht hb
  unfold thetaBar theta
  rw [fderiv_add hX.neg (hY.const_smul _), fderiv_neg, fderiv_const_smul hY,
      fderiv_add hX (hY.const_smul _), fderiv_const_smul hY, map_add, map_smulₛₗ,
      isotropy_skew hg hX hx hKX, isotropy_skew hg hY hy hKY]
  simp

/-- The adjoint relation for the covariant linearizations in §4.4. -/
theorem conj_adjoint_covariant (A : E →L[ℂ] E →L[ℂ] E)
    (hg : ∀ u v, g p u v = (inner ℂ u v).re)
    (hX : DifferentiableAt ℂ X p) (hY : DifferentiableAt ℂ Y p)
    (hKX : ∀ u v, metricLie g X p u v = 0)
    (hKY : ∀ u v, metricLie g Y p u v = 0)
    (ht : theta X Y p = 0) (hb : thetaBar X Y p = 0) :
    linearization A (thetaBar X Y) p = (linearization A (theta X Y) p)† := by
  rw [linearization_at_zero A ht, linearization_at_zero A hb]
  exact conj_adjoint hg hX hY hKX hKY ht hb

end NonlinearBKNMorphism.HarmonicMetric
