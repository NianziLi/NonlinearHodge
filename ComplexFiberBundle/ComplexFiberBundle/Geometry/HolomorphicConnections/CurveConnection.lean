import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel

/-! # Flatness over a complex curve

In adapted coordinates every horizontal lift is a scalar multiple of the
lift of the unit base field. The derivatives of that generator cancel
from the bracket. This uses the actual Lie bracket of vector fields.
-/

noncomputable section

namespace NonlinearHodge.PaperGeometry.CurveConnection

open VectorField

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

def horizontalGenerator (Γ : ℂ × V → V) (x : ℂ × V) : ℂ × V := (1, Γ x)

def lift (Γ : ℂ × V → V) (u : ℂ → ℂ) (x : ℂ × V) : ℂ × V :=
  u x.1 • horizontalGenerator Γ x

/-- The curvature bracket of any two local base vector fields is zero for
a holomorphic connection in a chart over a curve. -/
theorem lieBracket_lift (Γ : ℂ × V → V) (u v : ℂ → ℂ) (x : ℂ × V)
    (hΓ : DifferentiableAt ℂ Γ x) (hu : DifferentiableAt ℂ u x.1)
    (hv : DifferentiableAt ℂ v x.1) :
    lieBracket ℂ (lift Γ u) (lift Γ v) x = lift Γ (lieBracket ℂ u v) x := by
  let H := horizontalGenerator Γ
  let a := u ∘ (Prod.fst : ℂ × V → ℂ)
  let b := v ∘ (Prod.fst : ℂ × V → ℂ)
  have proj : HasFDerivAt (Prod.fst : ℂ × V → ℂ) (ContinuousLinearMap.fst ℂ ℂ V) x :=
    (ContinuousLinearMap.fst ℂ ℂ V).hasFDerivAt
  have ha : DifferentiableAt ℂ a x := hu.comp x proj.differentiableAt
  have hb : DifferentiableAt ℂ b x := hv.comp x proj.differentiableAt
  have hH : DifferentiableAt ℂ H x := (differentiableAt_const _).prodMk hΓ
  have han (w : ℂ × V) : fderiv ℂ a x w = fderiv ℂ u x.1 w.1 := by
    rw [fderiv_comp x hu proj.differentiableAt, proj.fderiv]
    rfl
  have hbn (w : ℂ × V) : fderiv ℂ b x w = fderiv ℂ v x.1 w.1 := by
    rw [fderiv_comp x hv proj.differentiableAt, proj.fderiv]
    rfl
  change fderiv ℂ (fun y => b y • H y) x (a x • H x) -
    fderiv ℂ (fun y => a y • H y) x (b x • H x) =
      (fderiv ℂ v x.1 (u x.1) - fderiv ℂ u x.1 (v x.1)) • H x
  rw [fderiv_fun_smul hb hH, fderiv_fun_smul ha hH]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, han, hbn, map_smul, smul_smul, sub_smul]
  have hfst : (H x).1 = 1 := rfl
  rw [hfst, smul_add, smul_add, smul_smul (a x) (b x), smul_smul (b x) (a x),
    mul_comm (b x) (a x), smul_smul (a x), smul_smul (b x)]
  have derivOne (g : ℂ → ℂ) (c : ℂ) : c * fderiv ℂ g x.1 1 = fderiv ℂ g x.1 c := by
    change c • fderiv ℂ g x.1 1 = _
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [derivOne v (a x), derivOne u (b x)]
  abel

end NonlinearHodge.PaperGeometry.CurveConnection
