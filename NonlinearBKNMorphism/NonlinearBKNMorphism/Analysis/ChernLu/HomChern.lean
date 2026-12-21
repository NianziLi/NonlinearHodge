import NonlinearBKNMorphism.Analysis.ChernLu.HomColumns
import NonlinearBKNMorphism.Analysis.ChernLu.ChernUnitary

/-!
# Chern connection of a Hom bundle

Differentiate the evaluation identity in a pair of moving frames. In
unitary coordinates the resulting connection is the difference between
the actions of the target and source Chern forms.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart

open Complex Filter Chern
open scoped ContDiff Topology

set_option maxHeartbeats 240000

variable {ι E V T : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {x : E}

local notation "U" => EuclideanSpace ℂ ι
local notation "F" => Columns ι V

omit [FiniteDimensional ℂ V] in
theorem pull_at {J : T → V ≃L[ℂ] V} {M : T → V → V} {u : E → T}
    (hJ : At J M (u x)) (hu : DifferentiableAt ℂ u x) :
    At (J ∘ u) (fun v => M (fderiv ℝ u x v)) x := by
  have hd := hJ.diff.hasFDerivAt.comp x (hu.restrictScalars ℝ).hasFDerivAt
  refine ⟨hd.differentiableAt, fun v => hJ.metric _, ?_⟩
  intro v a
  have he : fderiv ℝ u x (I • v) = I • fderiv ℝ u x v := by
    rw [hu.fderiv_restrictScalars ℝ]
    exact map_smul (fderiv ℂ u x) I v
  have hh : realMatrix (J ∘ u) = realMatrix J ∘ u := rfl
  unfold column
  dsimp only [Function.comp_apply]
  rw [hh,hd.fderiv,ContinuousLinearMap.comp_apply,he,ContinuousLinearMap.comp_apply]
  exact hJ.hol (fderiv ℝ u x v) a

def moving (A : E → U ≃L[ℂ] U) (D : E → V ≃L[ℂ] V) (y : E) : F ≃L[ℂ] F :=
  tensor (A y) (D y)

theorem hol_moving {A : E → U ≃L[ℂ] U} {D : E → V ≃L[ℂ] V}
    (hA : DifferentiableAt ℂ (op A) x) (hD : DifferentiableAt ℂ (op D) x) :
    DifferentiableAt ℂ (op (moving A D)) x := by
  have hi : DifferentiableAt ℂ (fun y => (A y).symm.toContinuousLinearMap) x := by
    have h := (contDiffAt_map_inverse (n := 1) (A x)).differentiableAt one_ne_zero
    apply (h.comp x hA).congr_of_eventuallyEq
    exact Eventually.of_forall fun y => (ContinuousLinearMap.inverse_equiv (A y)).symm
  exact ((post (ι := ι)).differentiableAt.comp x hD).clm_comp
    ((pre (V := V)).differentiableAt.comp x hi)

theorem map_form {W Z : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] {H : E → W →L[ℂ] W}
    (L : (W →L[ℂ] W) →L[ℂ] (Z →L[ℂ] Z)) (hd : ContDiffAt ℝ ∞ H x) :
    ContDiffAt ℝ ∞ (fun y => (L (H y)).restrictScalars ℝ) x := by
  have h := (L.contDiff.contDiffAt.restrict_scalars ℝ).comp x hd
  exact (ContinuousLinearMap.restrictScalarsL ℂ Z Z ℝ ℝ).contDiff.contDiffAt.comp x h

theorem smooth_moving {A : E → U ≃L[ℂ] U} {D : E → V ≃L[ℂ] V}
    (hA : ContDiffAt ℝ ∞ (op A) x) (hD : ContDiffAt ℝ ∞ (op D) x) :
    ContDiffAt ℝ ∞ (realMatrix (moving A D)) x := by
  have hi : ContDiffAt ℝ ∞ (fun y => (A y).symm.toContinuousLinearMap) x := by
    have h := (contDiffAt_map_inverse (n := ∞) (A x)).restrict_scalars ℝ
    apply (h.comp x hA).congr_of_eventuallyEq
    exact Eventually.of_forall fun y => (ContinuousLinearMap.inverse_equiv (A y)).symm
  have he : realMatrix (moving A D) =
      fun y => ((post (ι := ι) (op D y)).restrictScalars ℝ).comp
        ((pre (V := V) (A y).symm.toContinuousLinearMap).restrictScalars ℝ) := by
    funext y
    apply ContinuousLinearMap.ext
    intro a
    exact tensor_apply (A y) (D y) a
  rw [he]
  have h₁ := map_form (post (ι := ι) (V := V)) hD
  have h₂ := map_form (pre (ι := ι) (V := V)) hi
  exact h₁.clm_comp h₂

private def evalR : F →L[ℝ] U →L[ℝ] V :=
  (ContinuousLinearMap.restrictScalarsL ℂ U V ℝ ℝ).comp
    (eval.toContinuousLinearMap.restrictScalars ℝ)

private theorem derivative_eval {A : E → U ≃L[ℂ] U} {D : E → V ≃L[ℂ] V}
    (hA : DifferentiableAt ℝ (realMatrix A) x)
    (hD : DifferentiableAt ℝ (realMatrix D) x)
    (hJ : DifferentiableAt ℝ (realMatrix (moving A D)) x)
    (X : E) (a : F) (v : U) :
    eval (moving A D x a) (fderiv ℝ (realMatrix A) x X v) +
      eval (fderiv ℝ (realMatrix (moving A D)) x X a) (A x v) =
      fderiv ℝ (realMatrix D) x X (eval a v) := by
  have h₁ := evalR.hasFDerivAt.comp x
    (hJ.hasFDerivAt.clm_apply (hasFDerivAt_const a x))
  have h₂ := h₁.clm_apply (hA.hasFDerivAt.clm_apply (hasFDerivAt_const v x))
  have h₃ := hD.hasFDerivAt.clm_apply (hasFDerivAt_const (eval a v) x)
  have he : (fun y => evalR (realMatrix (moving A D) y a) (realMatrix A y v)) =
      fun y => realMatrix D y (eval a v) := by
    funext y
    change eval (tensor (A y) (D y) a) (A y v) = D y (eval a v)
    rw [eval_tensor,ContinuousLinearEquiv.symm_apply_apply]
  have h₄ := DFunLike.congr_fun
    (h₂.unique (h₃.congr_of_eventuallyEq (EventuallyEq.of_eq he))) X
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    _root_.zero_apply, map_zero, zero_add] at h₄
  exact h₄

def induced (P : E → U →L[ℂ] U) (Q : E → V →L[ℂ] V) (X : E) (a : F) : F :=
  -(pre (P X) a) + post (Q X) a

private theorem cov_eval {P : E → U →L[ℂ] U} {Q : E → V →L[ℂ] V}
    {A : E → U ≃L[ℂ] U} {D : E → V ≃L[ℂ] V}
    (hA : At A (fun X a => P X a) x)
    (hD : At D (fun X a => Q X a) x)
    (hJ : DifferentiableAt ℝ (realMatrix (moving A D)) x)
    (X : E) (a : F) (v : U) :
    eval (column (moving A D) (induced P Q) x X a) (A x v) +
        eval (moving A D x a) (column A (fun X w => P X w) x X v) =
      column D (fun X w => Q X w) x X (eval a v) := by
  have he : eval (moving A D x a) (A x v) = D x (eval a v) := by
    rw [moving,eval_tensor,ContinuousLinearEquiv.symm_apply_apply]
  have hd := derivative_eval hA.diff hD.diff hJ X a v
  simp only [column, induced, map_add, map_neg, _root_.add_apply, _root_.neg_apply,
    eval_pre, eval_post, he]
  rw [← hd]
  abel

theorem induced_at {P : E → U →L[ℂ] U} {Q : E → V →L[ℂ] V}
    {A : E → U ≃L[ℂ] U} {D : E → V ≃L[ℂ] V}
    (hA : At A (fun X a => P X a) x)
    (hD : At D (fun X a => Q X a) x)
    (hJ : DifferentiableAt ℝ (realMatrix (moving A D)) x) :
    At (moving A D) (induced P Q) x := by
  refine ⟨hJ, ?_, ?_⟩
  · intro X a b
    have hs := pre_skew (P X) (hA.metric X) a b
    have ht := post_skew (Q X) (hD.metric X) a b
    simp only [induced, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right]
    linear_combination ht - hs
  intro X a
  apply ext
  intro w
  obtain ⟨v,rfl⟩ := (A x).surjective w
  have hd := cov_eval hA hD hJ (I • X) a v
  rw [hA.hol, hD.hol, map_smul, ← cov_eval hA hD hJ X a v, smul_add] at hd
  rw [map_smul, _root_.smul_apply]
  exact add_right_cancel hd

end NonlinearBKNMorphism.ChernLu.HomChart

