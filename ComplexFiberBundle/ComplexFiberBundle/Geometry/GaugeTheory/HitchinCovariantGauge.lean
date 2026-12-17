import ComplexFiberBundle.Geometry.GaugeTheory.HitchinGaugeTransitions

/-! # Covariance of the infinitesimal connection equation -/

noncomputable section

open Set Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {E A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Differentiation of the local adjoint representative under the
change of frame g. -/
theorem fderiv_conjugated_gauge_apply {g ζ : E → A} {x : E}
    {dg dζ : E →L[ℝ] A} (frameDerivative : HasFDerivAt g dg x)
    (gaugeDerivative : HasFDerivAt ζ dζ x) (unit : IsUnit (g x)) (w : E) :
    let k := Ring.inverse (g x)
    fderiv ℝ (fun y => g y * ζ y * Ring.inverse (g y)) x w =
      dg w * ζ x * k + g x * dζ w * k - (g x * ζ x * k) * dg w * k := by
  let k := Ring.inverse (g x)
  have hInv : HasFDerivAt Ring.inverse
      (-(ContinuousLinearMap.mulLeftRight ℝ A k k)) (g x) := by
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) unit.unit
    have eq : (↑unit.unit⁻¹ : A) = k :=
      (Ring.inverse_unit unit.unit).symm.trans (congrArg Ring.inverse unit.unit_spec)
    rw [eq,unit.unit_spec] at h
    exact h
  have di := hInv.comp x frameDerivative
  have da := (frameDerivative.mul' gaugeDerivative).mul' di
  change fderiv ℝ (g * ζ * (Ring.inverse ∘ g)) x w = _
  rw [da.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  change (g x * ζ x) * -(k * dg w * k) + (g x * dζ w + dg w * ζ x) * k = _
  noncomm_ring

/-- The inhomogeneous term in a change of frame for the connection
cancels the derivatives of the frame in the adjoint gauge equation.
This is the overlap identity for the equation δA = D_A ζ. -/
theorem covariantGaugeEquation_changeFrame {g ζ : E → A} {x : E}
    {dg dζ : E →L[ℝ] A} (frameDerivative : HasFDerivAt g dg x)
    (gaugeDerivative : HasFDerivAt ζ dζ x) (unit : IsUnit (g x))
    (a h : E →L[ℝ] A) (w : E)
    (equation : h w = dζ w + a w * ζ x - ζ x * a w) :
    let k := Ring.inverse (g x)
    let transformed : E → A := fun y => g y * ζ y * Ring.inverse (g y)
    let b := g x * a w * k - dg w * k
    g x * h w * k =
      fderiv ℝ transformed x w + b * transformed x - transformed x * b := by
  let k := Ring.inverse (g x)
  have ik : k * g x = 1 := Ring.inverse_mul_cancel _ unit
  have remove (u v : A) : u * k * (g x * v * k) = u * v * k := by
    calc
      _ = u * (k * g x) * v * k := by noncomm_ring
      _ = _ := by rw [ik,mul_one]
  dsimp only
  rw [fderiv_conjugated_gauge_apply frameDerivative gaugeDerivative unit, equation]
  change g x * (dζ w + a w * ζ x - ζ x * a w) * k =
    dg w * ζ x * k + g x * dζ w * k - g x * ζ x * k * dg w * k +
     (g x * a w * k - dg w * k) * (g x * ζ x * k) -
     (g x * ζ x * k) * (g x * a w * k - dg w * k)
  simp only [sub_mul,mul_sub,remove]
  noncomm_ring

end NonlinearHodge.PaperGeometry.RelativeHolonomy
