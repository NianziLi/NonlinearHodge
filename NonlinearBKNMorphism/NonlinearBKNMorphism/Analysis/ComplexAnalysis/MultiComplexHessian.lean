import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.DifferentiableColumns

/-! # Holomorphicity of the complex Jacobian from real second derivatives -/

noncomputable section
open Complex Filter
open scoped Topology ContDiff

namespace NonlinearHodge.PaperGeometry.MultiComplexRegularity

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

/-- Mixed real derivatives commute and the differential is complex linear
in the evaluated direction. Consequently every column of the Jacobian is holomorphic. -/
theorem differentiableAt_fderiv_apply_of_real_smooth {f : E → F} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) (hs : ContDiffAt ℝ ∞ f x) (v : E) :
    DifferentiableAt ℂ (fun y => fderiv ℂ f y v) x := by
  let H := fderiv ℝ (fderiv ℝ f) x
  let L (w : E) : E →L[ℝ] F := ((ContinuousLinearMap.apply ℝ F) w).comp H
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((contDiffAt_infty.mp hs 2).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have D (w : E) : HasFDerivAt (fun y => fderiv ℂ f y w) (L w) x := by
    apply ((((ContinuousLinearMap.apply ℝ F) w).hasFDerivAt).comp x h2.hasFDerivAt).congr_of_eventuallyEq
    filter_upwards [hf] with y hy
    have eq := (hy.hasFDerivAt.restrictScalars ℝ).fderiv
    exact congrArg (fun h : E →L[ℝ] F => h w) eq.symm
  have symm (u w : E) : H u w = H w u :=
    second_derivative_symmetric_of_eventually_of_real
      (hf.mono fun _ hy => (hy.restrictScalars ℝ).hasFDerivAt) h2.hasFDerivAt u w
  have eqI (u w : E) : H u (I • w) = I • H u w := by
    have eq : L (I • w) = I • L w := (D (I • w)).unique
      (((D w).const_smul I).congr_of_eventuallyEq (Filter.Eventually.of_forall
        (fun y => (fderiv ℂ f y).map_smul I w)))
    exact congrArg (fun h : E →L[ℝ] F => h u) eq
  apply LocalDolbeault.differentiableAt_of_dbar_eq_zero (D v).differentiableAt
  apply ContinuousLinearMap.ext
  intro u
  change (2 : ℂ)⁻¹ • (fderiv ℝ (fun y => fderiv ℂ f y v) x u +
    I • fderiv ℝ (fun y => fderiv ℂ f y v) x (I • u)) = 0
  rw [(D v).fderiv]
  change (2 : ℂ)⁻¹ • (H u v + I • H (I • u) v) = 0
  rw [symm (I • u) v, eqI, symm v u, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel,
    smul_zero]

theorem differentiableAt_jacobian_of_real_smooth [FiniteDimensional ℂ E] {f : E → F} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) (hs : ContDiffAt ℝ ∞ f x) :
    DifferentiableAt ℂ (fderiv ℂ f) x :=
  differentiableAt_of_columns (differentiableAt_fderiv_apply_of_real_smooth hf hs)

end NonlinearHodge.PaperGeometry.MultiComplexRegularity
