import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Metric preservation in unitary product charts

A relative two-form in a unitary chart is independent of the base
coordinates. Its Lie derivative along a real horizontal lift is exactly
the Lie derivative of the model form along the vertical field in that
chart. The formulas use actual directional derivatives and Lie brackets.
-/

noncomputable section

namespace NonlinearHodge.PaperGeometry.UnitaryProduct

open VectorField

variable {B V : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Evaluate the Lie derivative on the two constant model-fiber fields. -/
def lieDerivative (ω : V → V →L[ℝ] V →L[ℝ] ℝ) (A : V → V) (z v w : V) : ℝ :=
  fderiv ℝ (fun y => ω y v w) z (A z) -
    ω z (lieBracket ℝ A (fun _ => v) z) w -
    ω z v (lieBracket ℝ A (fun _ => w) z)

def horizontalLieDerivative (ω : V → V →L[ℝ] V →L[ℝ] ℝ) (A : B × V → V)
    (b : B) (p : B × V) (v w : V) : ℝ :=
  let H : B × V → B × V := fun y => (b, A y)
  fderiv ℝ (fun y : B × V => ω y.2 v w) p (H p) -
    ω p.2 (lieBracket ℝ H (fun _ => (0, v)) p).2 w -
    ω p.2 v (lieBracket ℝ H (fun _ => (0, w)) p).2

theorem horizontalLieDerivative_eq {ω : V → V →L[ℝ] V →L[ℝ] ℝ} {A : B × V → V}
    {p : B × V} (hA : DifferentiableAt ℝ A p)
    (hω : ∀ v w, DifferentiableAt ℝ (fun z => ω z v w) p.2) (b : B) (v w : V) :
    horizontalLieDerivative ω A b p v w =
      lieDerivative ω (fun z => A (p.1, z)) p.2 v w := by
  have proj : HasFDerivAt (Prod.snd : B × V → V) (ContinuousLinearMap.snd ℝ B V) p :=
    (ContinuousLinearMap.snd ℝ B V).hasFDerivAt
  have hW : HasFDerivAt (fun y => (b, A y))
      ((0 : (B × V) →L[ℝ] B).prod (fderiv ℝ A p)) p :=
    (hasFDerivAt_const (𝕜 := ℝ) b p).prodMk hA.hasFDerivAt
  have embed := hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2
  have hslice := hA.hasFDerivAt.comp p.2 embed
  have hp : fderiv ℝ (fun y : B × V => ω y.2 v w) p =
      (fderiv ℝ (fun z => ω z v w) p.2).comp (ContinuousLinearMap.snd ℝ B V) :=
    ((hω v w).hasFDerivAt.comp p proj).fderiv
  unfold horizontalLieDerivative lieDerivative lieBracket
  dsimp only []
  have hs : fderiv ℝ (fun z => A (p.1, z)) p.2 =
      (fderiv ℝ A p).comp (ContinuousLinearMap.inr ℝ B V) := hslice.fderiv
  rw [hp, hW.fderiv, hs]
  simp

theorem preserves_of_vertical_symmetry {ω : V → V →L[ℝ] V →L[ℝ] ℝ} {A : B × V → V}
    {p : B × V} (hA : DifferentiableAt ℝ A p)
    (hω : ∀ v w, DifferentiableAt ℝ (fun z => ω z v w) p.2)
    (symmetry : ∀ v w, lieDerivative ω (fun z => A (p.1, z)) p.2 v w = 0)
    (b : B) (v w : V) : horizontalLieDerivative ω A b p v w = 0 :=
  (horizontalLieDerivative_eq hA hω b v w).trans (symmetry v w)

/-- Lie derivative on arbitrary smooth vertical test fields in the
product chart. Both Lie brackets are evaluated in the total space. -/
def lieDerivativeOnVerticalFields (ω : V → V →L[ℝ] V →L[ℝ] ℝ)
    (H : B × V → B × V) (U W : B × V → V) (p : B × V) : ℝ :=
  fderiv ℝ (fun y => ω y.2 (U y) (W y)) p (H p) -
    ω p.2 (lieBracket ℝ H (fun y => (0, U y)) p).2 (W p) -
    ω p.2 (U p) (lieBracket ℝ H (fun y => (0, W y)) p).2

/-- The derivatives of the vertical test fields cancel. A second lift
can be used to evaluate the tensor whenever its value and vertical
derivatives agree with those of the original lift. -/
theorem lieDerivativeOnVerticalFields_eq {ω : V → V →L[ℝ] V →L[ℝ] ℝ}
    {H H' : B × V → B × V} {U W : B × V → V} {p : B × V}
    (hω : DifferentiableAt ℝ ω p.2) (hU : DifferentiableAt ℝ U p)
    (hW : DifferentiableAt ℝ W p) (hHp : H p = H' p)
    (hH : ∀ v : V, (fderiv ℝ H p (0,v)).2 = (fderiv ℝ H' p (0,v)).2) :
    lieDerivativeOnVerticalFields ω H U W p =
      lieDerivativeOnVerticalFields ω H' (fun _ => U p) (fun _ => W p) p := by
  let snd : (B × V) →L[ℝ] V := ContinuousLinearMap.snd ℝ B V
  have hd : HasFDerivAt ω (fderiv ℝ ω p.2) p.2 :=
    DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (f := ω) (x := p.2) hω
  have hbase : HasFDerivAt (fun y : B × V => ω y.2)
      ((fderiv ℝ ω p.2).comp snd) p :=
    HasFDerivAt.comp (f := (Prod.snd : B × V → V)) (g := ω) p hd
      (show HasFDerivAt (Prod.snd : B × V → V) snd p from snd.hasFDerivAt)
  have var := (hbase.clm_apply hU.hasFDerivAt).clm_apply hW.hasFDerivAt
  have fix := (hbase.clm_apply (hasFDerivAt_const (U p) p)).clm_apply
    (hasFDerivAt_const (W p) p)
  have u := (hasFDerivAt_const (𝕜 := ℝ) (0 : B) p).prodMk hU.hasFDerivAt
  have w := (hasFDerivAt_const (𝕜 := ℝ) (0 : B) p).prodMk hW.hasFDerivAt
  unfold lieDerivativeOnVerticalFields lieBracket
  rw [var.fderiv, fix.fderiv, u.fderiv, w.fderiv, hHp]
  simp only [add_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, zero_apply,
    sub_apply, Prod.snd_sub, Prod.snd_neg, fderiv_const_apply,
    neg_apply, zero_sub, map_sub, map_neg, map_zero, zero_add,
    sub_neg_eq_add, hH]
  ring

end NonlinearHodge.PaperGeometry.UnitaryProduct
