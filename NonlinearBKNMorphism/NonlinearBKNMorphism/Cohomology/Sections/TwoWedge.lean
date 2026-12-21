import NonlinearBKNMorphism.Cohomology.Sections.ExactForms
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorEvaluation

/-!
# Exterior multiplication by a two-form

Two applications of alternating uncurrying give a sum over ordered pairs.
Each unordered pair occurs twice, hence the factor one half.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Coupling
open scoped ContDiff

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}

private def scalarCompose {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (a : U →L[ℝ] E →L[ℝ] ℝ) (l : (E →L[ℝ] W) →L[ℝ] F) : W →L[ℝ] U →L[ℝ] F :=
  let t := ((ContinuousLinearMap.smulRightL ℝ E W).comp a).flip
  (ContinuousLinearMap.compL ℝ U _ _ l).comp t

/-- Prepend a covector to an alternating form. -/
private def prependL :
    (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin (k+1)]→L[ℝ] ℝ :=
  let a := (asOne (C := E)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let l := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E ℝ
  scalarCompose a l

private theorem prependL_apply (σ : E [⋀^Fin k]→L[ℝ] ℝ)
    (β : E [⋀^Fin 1]→L[ℝ] ℝ) (v : Fin (k+1) → E) :
    prependL σ β v = ∑ i : Fin (k+1),
      (-1 : ℝ) ^ (i : ℕ) * β ![v i] * σ (v ∘ i.succAbove) := by
  change ContinuousAlternatingMap.alternatizeUncurryFin ((asOne.symm β).smulRight σ) v = _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : asOne.symm β (v i) = β ![v i] := by
    change β (fun _ => v i) = _
    congr 1
    funext j
    fin_cases j
    rfl
  rw [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply, he]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, smul_eq_mul, mul_assoc]
  rfl

/-- The exterior product of an alternating two-form with a form of any degree. -/
def twoWedge (α : TwoForm E) (σ : E [⋀^Fin k]→L[ℝ] ℝ) : E [⋀^Fin (k+2)]→L[ℝ] ℝ :=
  (2 : ℝ)⁻¹ • ContinuousAlternatingMap.alternatizeUncurryFin ((prependL σ).comp α.curryLeft)

/-- Ordered-pair expansion with the sign of the two successive omissions. -/
theorem twoWedge_apply (α : TwoForm E) (σ : E [⋀^Fin k]→L[ℝ] ℝ)
    (v : Fin (k+2) → E) :
    twoWedge α σ v = ∑ i : Fin (k+2), ∑ j : Fin (k+1),
      ((-1 : ℝ) ^ (i : ℕ) * (-1) ^ (j : ℕ) / 2) *
      α ![v i, v (i.succAbove j)] * σ ((v ∘ i.succAbove) ∘ j.succAbove) := by
  rw [twoWedge, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.comp_apply, prependL_apply]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (2 : ℝ)⁻¹ * ((-1) ^ (i : ℕ) * ((-1) ^ (j : ℕ) *
    α ![v i, v (i.succAbove j)] * σ ((v ∘ i.succAbove) ∘ j.succAbove))) = _
  ring

/-- Pullback commutes with exterior multiplication. -/
theorem twoWedge_comp (α : TwoForm E) (σ : E [⋀^Fin k]→L[ℝ] ℝ) (L : F →L[ℝ] E) :
    twoWedge (α.compContinuousLinearMap L) (σ.compContinuousLinearMap L) =
      (twoWedge α σ).compContinuousLinearMap L := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, twoWedge_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : L ∘ ![v i, v (i.succAbove j)] = ![L (v i), L (v (i.succAbove j))] := by
    funext t
    fin_cases t <;> rfl
  rw [he]
  rfl

variable {α : W → TwoForm E} {σ : W → E [⋀^Fin k]→L[ℝ] ℝ} {x : W}

theorem differentiableAt_twoWedge (hα : DifferentiableAt ℝ α x) (hσ : DifferentiableAt ℝ σ x) :
    DifferentiableAt ℝ (fun z => twoWedge (α z) (σ z)) x := by
  let c : TwoForm E →L[ℝ] E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
  let l := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k+1) ℝ E ℝ
  have h := (prependL.differentiableAt.comp x hσ).clm_comp (c.differentiableAt.comp x hα)
  exact (l.differentiableAt.comp x h).const_smul (2 : ℝ)⁻¹

theorem contDiffAt_twoWedge {r : WithTop ℕ∞}
    (hα : ContDiffAt ℝ r α x) (hσ : ContDiffAt ℝ r σ x) :
    ContDiffAt ℝ r (fun z => twoWedge (α z) (σ z)) x := by
  let c : TwoForm E →L[ℝ] E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
  let l := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k+1) ℝ E ℝ
  have h := (prependL.contDiff.contDiffAt.comp x hσ).clm_comp (c.contDiff.contDiffAt.comp x hα)
  have h' := l.contDiff.contDiffAt.comp x h
  exact (contDiffAt_const (c := (2 : ℝ)⁻¹)).smul h'

theorem contDiffAt_twoWedge_of_eval [FiniteDimensional ℝ E] {r : WithTop ℕ∞}
    (hα : ∀ v w, ContDiffAt ℝ r (fun z => α z ![v, w]) x)
    (hσ : ∀ v, ContDiffAt ℝ r (fun z => σ z v) x) :
    ContDiffAt ℝ r (fun z => twoWedge (α z) (σ z)) x := by
  refine contDiffAt_twoWedge (contDiffAt_of_exterior_eval α x ?_)
    (contDiffAt_of_exterior_eval σ x hσ)
  intro v
  have he : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
  simpa only [he] using hα (v 0) (v 1)

end NonlinearBKNMorphism.Bochner

