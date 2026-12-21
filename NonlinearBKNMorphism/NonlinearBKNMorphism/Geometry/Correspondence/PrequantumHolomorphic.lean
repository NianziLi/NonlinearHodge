import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic

/-!
# The holomorphic coefficient of the infinitesimal lift

For a connection form of type (1,0), the Hamiltonian equation and the
curvature identity cancel the non-complex-linear part of the derivative
of the local coefficient. The resulting complex derivative is explicit.
-/

namespace NonlinearBKNMorphism.ProjectiveMonodromy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] (A : E → E →L[ℂ] ℂ) (X : E → E) (h : E → ℝ) (x : E)
    (dA : DifferentiableAt ℝ A x) (dX : DifferentiableAt ℂ X x)
    (dh : DifferentiableAt ℝ h x)
    (he : ∀ v : E, (fderiv ℝ A x v) (X x) - (fderiv ℝ A x (X x)) v =
      Complex.I * (fderiv ℝ h x v : ℂ))

include dA dX dh he

theorem hamiltonian_coefficient_deriv :
    HasFDerivAt (fun y => A y (X y) - Complex.I * (h y : ℂ))
      ((A x).comp (fderiv ℂ X x) + fderiv ℝ A x (X x)) x := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ E ℂ ℝ ℝ
  have ha := (R.hasFDerivAt.comp x dA.hasFDerivAt).clm_apply
    (dX.hasFDerivAt.restrictScalars ℝ)
  have hh := (Complex.ofRealCLM.hasFDerivAt.comp x dh.hasFDerivAt).const_mul Complex.I
  refine hasFDerivAt_of_restrictScalars ℝ (ha.sub hh) ?_
  apply ContinuousLinearMap.ext
  intro v
  change A x (fderiv ℂ X x v) + fderiv ℝ A x (X x) v =
    A x (fderiv ℂ X x v) + fderiv ℝ A x v (X x) - Complex.I * (fderiv ℝ h x v : ℂ)
  rw [add_sub_assoc,← he v,sub_sub_cancel]

theorem hamiltonian_coefficient :
    DifferentiableAt ℂ (fun y => A y (X y) - Complex.I * (h y : ℂ)) x :=
  (hamiltonian_coefficient_deriv A X h x dA dX dh he).differentiableAt

end NonlinearBKNMorphism.ProjectiveMonodromy
