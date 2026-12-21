import NonlinearBKNMorphism.Cohomology.Dolbeault.LocalDolbeault
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Differentiating the scalar Cauchy transform

The analytic step factored here is differentiation under the convolution
integral. The reproducing identity of the Cauchy kernel is a separate
distributional statement.
-/

noncomputable section

open MeasureTheory Complex
open scoped Convolution

namespace NonlinearHodge.PaperGeometry.CauchyTransform

local notation "L" => ContinuousLinearMap.mul ℝ ℂ

def transform (kernel g : ℂ → ℂ) : ℂ → ℂ := kernel ⋆[L, volume] g

/-- Moving the Dolbeault derivative to the compactly supported factor is
justified by the compact-support convolution differentiation theorem. -/
theorem dbar_transform (kernel g : ℂ → ℂ) (hk : LocallyIntegrable kernel volume)
    (hg : ContDiff ℝ 1 g) (compact : HasCompactSupport g) (z v : ℂ) :
    LocalDolbeault.dbar (transform kernel g) z v =
      transform kernel (fun x => LocalDolbeault.dbar g x v) z := by
  let D := fderiv ℝ g
  have hD : Continuous D := hg.continuous_fderiv one_ne_zero
  have cD : HasCompactSupport D := compact.fderiv ℝ
  have d := compact.hasFDerivAt_convolution_right L hk hg z
  have ev (w : ℂ) :
      (fderiv ℝ (transform kernel g) z) w = ∫ t, kernel t * D (z - t) w := by
    exact congrArg (fun A : ℂ →L[ℝ] ℂ => A w) d.fderiv |>.trans
      (convolution_precompR_apply L hk cD hD z w)
  have int (w : ℂ) : Integrable (fun t => kernel t * D (z - t) w) volume := by
    let eval (u : ℂ →L[ℝ] ℂ) := u w
    have hc : HasCompactSupport (eval ∘ D) := cD.comp_left (show eval 0 = 0 from rfl)
    have hh : Continuous (eval ∘ D) := hD.clm_apply (continuous_const (y := w))
    exact hc.convolutionExists_right L hk hh z
  unfold LocalDolbeault.dbar
  rw [LocalDolbeault.antiPart_apply, ev v, ev (I • v)]
  change (2 : ℂ)⁻¹ * ((∫ t, kernel t * D (z - t) v) + I * ∫ t, kernel t * D (z - t) (I • v)) = _
  unfold transform
  rw [convolution_def, ← integral_const_mul, ← integral_add (int v),
    ← integral_const_mul]
  · apply integral_congr_ae
    filter_upwards with t
    rw [LocalDolbeault.antiPart_apply]
    change (2 : ℂ)⁻¹ * (kernel t * D (z - t) v + I * (kernel t * D (z - t) (I • v))) =
      kernel t * ((2 : ℂ)⁻¹ * (D (z - t) v + I * D (z - t) (I • v)))
    ring
  · exact (int (I • v)).const_mul I

end NonlinearHodge.PaperGeometry.CauchyTransform
