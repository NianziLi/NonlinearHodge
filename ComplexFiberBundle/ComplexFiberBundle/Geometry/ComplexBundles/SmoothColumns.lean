import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Finite-dimensional tests for smooth families of linear maps -/

noncomputable section
open scoped ContDiff

namespace NonlinearHodge.PaperGeometry.MultiComplexRegularity

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A family of linear maps out of a finite-dimensional space is real smooth
at a point if all its evaluations at fixed vectors are real smooth there. -/
theorem contDiffAt_clm_of_apply {𝕜 : Type*} [RCLike 𝕜]
    [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [NormedSpace 𝕜 F]
    [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [SMulCommClass 𝕜 ℝ F]
    (L : X → E →L[𝕜] F) (x : X)
    (h : ∀ w, ContDiffAt ℝ ∞ (fun y => L y w) x) : ContDiffAt ℝ ∞ L x := by
  classical
  let e := Module.finBasis 𝕜 E
  let column := fun i => ContinuousLinearMap.smulRightL 𝕜 E F
    (LinearMap.toContinuousLinearMap (e.coord i))
  have eq : L = fun y => ∑ i, column i (L y (e i)) := by
    funext y
    apply ContinuousLinearMap.ext
    intro w
    simp only [sum_apply]
    change L y w = ∑ i, e.repr w i • L y (e i)
    simpa only [map_sum, map_smul] using (congrArg (L y) (e.sum_repr w)).symm
  rw [eq]
  exact ContDiffAt.sum (fun i _ =>
    ((column i).restrictScalars ℝ).contDiff.contDiffAt.comp x (h (e i)))

/-- In a finite-dimensional complex target, testing real smoothness by
complex-linear functionals suffices. -/
theorem contDiffAt_of_dual [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (f : X → F) (x : X)
    (h : ∀ ℓ : F →L[ℂ] ℂ, ContDiffAt ℝ ∞ (fun y => ℓ (f y)) x) :
    ContDiffAt ℝ ∞ f x := by
  classical
  let e := Module.finBasis ℂ F
  let coeff := fun i => LinearMap.toContinuousLinearMap (e.coord i)
  have eq : f = fun y => ∑ i, coeff i (f y) • e i :=
    funext fun y => (e.sum_repr (f y)).symm
  rw [eq]
  exact ContDiffAt.sum (fun i _ =>
    ((((1 : ℂ →L[ℂ] ℂ).smulRight (e i)).restrictScalars ℝ).contDiff.contDiffAt.comp x (h (coeff i))))

end NonlinearHodge.PaperGeometry.MultiComplexRegularity
