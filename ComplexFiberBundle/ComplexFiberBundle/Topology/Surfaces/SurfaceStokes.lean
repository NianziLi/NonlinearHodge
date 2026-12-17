import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-! # Stokes' formula for compactly supported one-forms in real surface charts -/

noncomputable section

open MeasureTheory

namespace NonlinearHodge.PaperGeometry.SurfaceStokes

local notation "ℙ" => ℝ × ℝ

/-- The coefficient of dx ∧ dy in the derivative of a dx + b dy. -/
def exteriorCoefficient (a b : ℙ → ℂ) (z : ℙ) : ℂ :=
  fderiv ℝ b z (1,0) - fderiv ℝ a z (0,1)

private theorem integrable_directional {f : ℙ → ℂ}
    (smooth : ContDiff ℝ 1 f) (compact : HasCompactSupport f) (v : ℙ) :
    Integrable (fun z => fderiv ℝ f z v) (volume.prod volume) :=
  ((smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    (compact.fderiv_apply ℝ v)

theorem integral_partial_fst {f : ℙ → ℂ}
    (smooth : ContDiff ℝ 1 f) (compact : HasCompactSupport f) :
    ∫ z, fderiv ℝ f z (1,0) ∂volume.prod volume = 0 := by
  let dx : ℙ → ℂ := fun z => fderiv ℝ f z (1,0)
  change ∫ z, dx z ∂volume.prod volume = 0
  have hf := smooth.continuous.integrable_of_hasCompactSupport (μ := volume.prod volume) compact
  have hd : Integrable dx (volume.prod volume) := integrable_directional smooth compact (1,0)
  rw [integral_prod_symm dx hd]
  calc
    _ = ∫ _ : ℝ, (0 : ℂ) := integral_congr_ae (by
      filter_upwards [hf.prod_left_ae, hd.prod_left_ae] with y hy hy'
      refine integral_eq_zero_of_hasDerivAt_of_integrable (fun x => ?_) hy' hy
      have line := (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
      have df := (smooth.differentiable one_ne_zero (x,y)).hasFDerivAt
      exact df.comp_hasDerivAt x line)
    _ = 0 := integral_zero _ _

theorem integral_partial_snd {f : ℙ → ℂ}
    (smooth : ContDiff ℝ 1 f) (compact : HasCompactSupport f) :
    ∫ z, fderiv ℝ f z (0,1) ∂volume.prod volume = 0 := by
  let dy : ℙ → ℂ := fun z => fderiv ℝ f z (0,1)
  change ∫ z, dy z ∂volume.prod volume = 0
  have hf := smooth.continuous.integrable_of_hasCompactSupport (μ := volume.prod volume) compact
  have hd : Integrable dy (volume.prod volume) := integrable_directional smooth compact (0,1)
  rw [integral_prod dy hd]
  calc
    _ = ∫ _ : ℝ, (0 : ℂ) := integral_congr_ae (by
      filter_upwards [hf.prod_right_ae, hd.prod_right_ae] with x hx hx'
      refine integral_eq_zero_of_hasDerivAt_of_integrable (fun y => ?_) hx' hx
      have line := (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
      have df := (smooth.differentiable one_ne_zero (x,y)).hasFDerivAt
      exact df.comp_hasDerivAt y line)
    _ = 0 := integral_zero _ _

/-- Stokes on a plane chart for a continuously differentiable one-form
extended by zero with compact support. -/
theorem integral_exteriorCoefficient {a b : ℙ → ℂ} (a_smooth : ContDiff ℝ 1 a)
    (b_smooth : ContDiff ℝ 1 b) (a_compact : HasCompactSupport a) (b_compact : HasCompactSupport b) :
    ∫ z, exteriorCoefficient a b z ∂volume.prod volume = 0 := by
  simp only [exteriorCoefficient, integral_sub (integrable_directional b_smooth b_compact (1,0))
    (integrable_directional a_smooth a_compact (0,1)), integral_partial_fst b_smooth b_compact,
    integral_partial_snd a_smooth a_compact, sub_zero]

end NonlinearHodge.PaperGeometry.SurfaceStokes
