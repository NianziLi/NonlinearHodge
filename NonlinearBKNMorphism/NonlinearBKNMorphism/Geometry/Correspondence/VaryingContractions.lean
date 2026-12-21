import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Complex.Basic

/-!
# Contractions with varying base fields

For a vertical tensor, differentiating a contraction in a vertical
direction gives the same result as freezing the base field at the point.
The Lie bracket of contractions therefore depends only on the values of
the base fields at the projected point.
-/

noncomputable section
namespace NonlinearBKNMorphism.VaryingContractions

open Module VectorField

variable {D E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {π : D → E} {x : D} {v w : E → E}

section ContinuousLinear

variable {Φ : D → E →L[ℂ] D}

/-- The pointwise differentiability version of Mathlib's
`contDiffWithinAt_clm_apply`, using a finite coordinate equivalence. -/
theorem differentiableAt_of_apply
    (hΦ : ∀ b, DifferentiableAt ℂ (fun y => Φ y b) x) :
    DifferentiableAt ℂ Φ x := by
  let d := finrank ℂ E
  have hd : d = finrank ℂ (Fin d → ℂ) := (finrank_fin_fun ℂ).symm
  let e := ContinuousLinearEquiv.ofFinrankEq hd
  let t := (e.arrowCongr (1 : D ≃L[ℂ] D)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp Φ, ← t.symm_comp_self]
  exact t.symm.differentiableAt.comp x (differentiableAt_pi.mpr fun i => hΦ _)

theorem differentiableAt
    (hπ : DifferentiableAt ℂ π x)
    (hΦ : ∀ b, DifferentiableAt ℂ (fun y => Φ y b) x)
    (hv : DifferentiableAt ℂ v (π x)) :
    DifferentiableAt ℂ (fun y => Φ y (v (π y))) x :=
  (differentiableAt_of_apply hΦ).clm_apply (hv.comp x hπ)

/-- A direction in the kernel of the projection kills the derivative
of every coefficient pulled back from the base. -/
theorem fderiv_vertical
    (hπ : DifferentiableAt ℂ π x)
    (hΦ : ∀ b, DifferentiableAt ℂ (fun y => Φ y b) x)
    (hv : DifferentiableAt ℂ v (π x))
    {u : D} (hu : fderiv ℂ π x u = 0) :
    fderiv ℂ (fun y => Φ y (v (π y))) x u =
      fderiv ℂ (fun y => Φ y (v (π x))) x u := by
  have h := differentiableAt_of_apply hΦ
  have h₁ := fderiv_clm_apply h (hv.comp x hπ)
  have h₂ := fderiv_clm_apply h
    (differentiableAt_const (c := v (π x)) (𝕜 := ℂ) (x := x))
  rw [fderiv_comp x hv hπ] at h₁
  have hc : fderiv ℂ (fun _ : D => v (π x)) x = 0 :=
    (hasFDerivAt_const (v (π x)) x).fderiv
  rw [hc] at h₂
  exact (congrArg (fun A : D →L[ℂ] D => A u) h₁).trans (by
    rw [h₂]
    simp [hu])

/-- The bracket at the point is computed with constant base arguments. -/
theorem lieBracket_eq_frozen
    (hπ : DifferentiableAt ℂ π x)
    (hΦ : ∀ b, DifferentiableAt ℂ (fun y => Φ y b) x)
    (hvert : ∀ b, fderiv ℂ π x (Φ x b) = 0)
    (hv : DifferentiableAt ℂ v (π x))
    (hw : DifferentiableAt ℂ w (π x)) :
    lieBracket ℂ (fun y => Φ y (v (π y))) (fun y => Φ y (w (π y))) x =
      lieBracket ℂ (fun y => Φ y (v (π x))) (fun y => Φ y (w (π x))) x := by
  unfold lieBracket
  rw [fderiv_vertical hπ hΦ hw (hvert _),fderiv_vertical hπ hΦ hv (hvert _)]

theorem lieBracket_zero
    (hπ : DifferentiableAt ℂ π x)
    (hΦ : ∀ b, DifferentiableAt ℂ (fun y => Φ y b) x)
    (hvert : ∀ b, fderiv ℂ π x (Φ x b) = 0)
    (hbr : ∀ a b, lieBracket ℂ (fun y => Φ y a) (fun y => Φ y b) x = 0)
    (hv : DifferentiableAt ℂ v (π x))
    (hw : DifferentiableAt ℂ w (π x)) :
    lieBracket ℂ (fun y => Φ y (v (π y))) (fun y => Φ y (w (π y))) x = 0 :=
  (lieBracket_eq_frozen hπ hΦ hvert hv hw).trans (hbr _ _)

end ContinuousLinear

section Linear

variable {Φ : D → E →ₗ[ℂ] D}

theorem differentiableAt_linear
    (hπ : DifferentiableAt ℂ π x)
    (hΦ : ∀ b, DifferentiableAt ℂ (fun y => Φ y b) x)
    (hv : DifferentiableAt ℂ v (π x)) :
    DifferentiableAt ℂ (fun y => Φ y (v (π y))) x :=
  differentiableAt (Φ := fun y => (Φ y).toContinuousLinearMap) hπ hΦ hv

theorem lieBracket_zero_linear
    (hπ : DifferentiableAt ℂ π x)
    (hΦ : ∀ b, DifferentiableAt ℂ (fun y => Φ y b) x)
    (hvert : ∀ b, fderiv ℂ π x (Φ x b) = 0)
    (hbr : ∀ a b, lieBracket ℂ (fun y => Φ y a) (fun y => Φ y b) x = 0)
    (hv : DifferentiableAt ℂ v (π x))
    (hw : DifferentiableAt ℂ w (π x)) :
    lieBracket ℂ (fun y => Φ y (v (π y))) (fun y => Φ y (w (π y))) x = 0 :=
  lieBracket_zero (Φ := fun y => (Φ y).toContinuousLinearMap) hπ hΦ hvert hbr hv hw

end Linear

end NonlinearBKNMorphism.VaryingContractions
