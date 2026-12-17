import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinTwist
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Module

/-! # The hyperkähler gradient calculation for the energy potential -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.HitchinTwist

open InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (A B : V →ₗ[ℝ] V)
  (hA : ∀ v, A (A v) = -v) (hB : ∀ v, B (B v) = -v)
  (anti : ∀ v, B (A v) = -(A (B v)))
  (orthA : ∀ u v, @inner ℝ V _ (A u) (A v) = @inner ℝ V _ u v)

variable {φ ψ : V → ℝ} {x gφ gψ u w : V}

include hA orthA in
/-- The real part of the potential identity identifies the vector by the
real Riesz pairing. Both gradients are mathlib gradients. -/
theorem real_component_of_energy_identity
    (hφ : HasGradientAt φ gφ x) (hψ : HasGradientAt ψ gψ x)
    (potential : ∀ v, @inner ℝ V _ u v = fderiv ℝ φ x v - fderiv ℝ ψ x (A v)) :
    u = gφ + A gψ := by
  apply ext_inner_right ℝ
  intro v
  rw [potential, (hasGradientAt_iff_hasFDerivAt.mp hφ).fderiv,
    (hasGradientAt_iff_hasFDerivAt.mp hψ).fderiv, inner_add_left]
  have h := orthA gψ (A v)
  rw [hA, inner_neg_right] at h
  rw [toDual_apply_apply, toDual_apply_apply, ← h, sub_neg_eq_add]

include hA hB anti orthA in
/-- The real tangent form of the energy-gradient lemma in the semisimple
calculation. The right side is the four-term expression appearing there. -/
theorem energy_gradient_formula
    (hφ : HasGradientAt φ gφ x) (hψ : HasGradientAt ψ gψ x)
    (potential : ∀ v, @inner ℝ V _ u v = fderiv ℝ φ x v - fderiv ℝ ψ x (A v)) :
    u = (2 : ℝ) • (w - A (B w)) ↔
      w = (4 : ℝ)⁻¹ • (gφ + A (B gφ) + A gψ + B gψ) := by
  have hu := real_component_of_energy_identity A hA orthA hφ hψ potential
  let J := A.comp B
  have square (v : V) : J (J v) = -v := product_square A B hA hB anti v
  have JA (v : V) : J (A v) = B v := by
    change A (B (A v)) = B v
    rw [anti, map_neg, hA, neg_neg]
  change u = (2 : ℝ) • (w - J w) ↔ w = (4 : ℝ)⁻¹ • (gφ + J gφ + A gψ + B gψ)
  have sum : u + J u = gφ + J gφ + A gψ + B gψ := by
    rw [hu, map_add, JA]
    abel
  rw [← sum]
  constructor
  · intro h
    rw [h, map_smul, map_sub, square]
    module
  · intro h
    rw [h, map_smul, map_add, square]
    module

end NonlinearHodge.PaperGeometry.HitchinTwist
