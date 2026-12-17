import ComplexFiberBundle.Geometry.GaugeTheory.HitchinParallelRadialFrame
import Mathlib.Topology.LocallyConstant.Basic

/-! # Flat transition functions between parallel frames -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {E F A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The transition from one parallel frame to another has zero
derivative where the two connection forms satisfy the gauge law.
Both frame functions in this statement use the same base coordinates. -/
theorem hasFDerivAt_parallelFrame_transition {g u v : E → A} {x : E}
    {dg : E →L[ℝ] A} (dFrame : HasFDerivAt g dg x) (unit : IsUnit (v x))
    (a b : E →L[ℝ] A)
    (du : HasFDerivAt u ((-a).smulRight (u x)) x)
    (dv : HasFDerivAt v ((-b).smulRight (v x)) x)
    (compat : ∀ w, b w * g x = g x * a w - dg w) :
    HasFDerivAt (fun y => Ring.inverse (v y) * g y * u y) (0 : E →L[ℝ] A) x := by
  let k := Ring.inverse (v x)
  have hInv : HasFDerivAt Ring.inverse
      (-(ContinuousLinearMap.mulLeftRight ℝ A k k)) (v x) := by
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) unit.unit
    have eq : (↑unit.unit⁻¹ : A) = k :=
      (Ring.inverse_unit unit.unit).symm.trans (congrArg Ring.inverse unit.unit_spec)
    rw [eq,unit.unit_spec] at h
    exact h
  refine (((hInv.comp x dv).mul' dFrame).mul' du).congr_fderiv ?_
  ext w
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.zero_apply]
  change k * g x * (-(a w) * u x) +
    (k * dg w + -(k * (-(b w) * v x) * k) * g x) * u x = 0
  have simplifyInverse : -(k * (-(b w) * v x) * k) = k * b w := by
    rw [neg_mul, mul_neg, neg_mul, neg_neg, mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ unit, mul_one]
  rw [simplifyInverse, mul_assoc k (b w), compat]
  noncomm_ring

/-- The transition between radial parallel frames in two compatible
coordinate charts is locally constant on their overlap. -/
theorem isLocallyConstant_parallelRadialTransition
    (a : C(E,E →L[ℝ] A)) (b : C(F,F →L[ℝ] A))
    (smoothA : ContDiff ℝ 1 a) (smoothB : ContDiff ℝ 1 b)
    {U : Set E} {V : Set F} (openU : IsOpen U) (openV : IsOpen V)
    (convexU : Convex ℝ U) (convexV : Convex ℝ V)
    (flatA : ∀ x ∈ U, ∀ w z, matrixCurvature a x w z = 0)
    (flatB : ∀ x ∈ V, ∀ w z, matrixCurvature b x w z = 0)
    {o : E} {p : F} (ho : o ∈ U) (hp : p ∈ V)
    {W : Set E} (openW : IsOpen W) (subset : W ⊆ U)
    (coordinate : E → F) (intoV : MapsTo coordinate W V) (g : E → A)
    (dCoordinate : DifferentiableOn ℝ coordinate W) (dg : DifferentiableOn ℝ g W)
    (compat : ∀ x ∈ W, ∀ w, b (coordinate x) (fderiv ℝ coordinate x w) * g x =
      g x * a x w - fderiv ℝ g x w) :
    IsLocallyConstant (fun x : W =>
      Ring.inverse (radialTransport b p (coordinate x.val - p)) * g x.val *
        radialTransport a o (x.val - o)) := by
  let u := fun x => radialTransport a o (x - o)
  let v := fun x => radialTransport b p (coordinate x - p)
  let c := fun x => Ring.inverse (v x) * g x * u x
  have derivative (x : E) (hx : x ∈ W) : HasFDerivAt c (0 : E →L[ℝ] A) x := by
    have du := hasFDerivAt_parallelRadialFrame_of_flat a smoothA openU convexU flatA ho (subset hx)
    have dv := hasFDerivAt_parallelRadialFrame_of_flat b smoothB openV convexV flatB hp (intoV hx)
    have dx := ((dCoordinate x hx).differentiableAt (openW.mem_nhds hx)).hasFDerivAt
    refine hasFDerivAt_parallelFrame_transition
      ((dg x hx).differentiableAt (openW.mem_nhds hx)).hasFDerivAt
      (isUnit_radialTransport b p (coordinate x)) (a x) ((b (coordinate x)).comp (fderiv ℝ coordinate x))
      du ((dv.comp x dx).congr_fderiv ?_) (compat x hx)
    ext w
    simp [v]
  have locally := openW.isOpen_inter_preimage_of_fderiv_eq_zero
    (fun x hx => (derivative x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (derivative x hx).fderiv)
  intro S
  convert (locally S).preimage continuous_subtype_val using 1
  ext x
  simp only [mem_preimage, mem_inter_iff, x.property, true_and]
  rfl

end NonlinearHodge.PaperGeometry.RelativeHolonomy
