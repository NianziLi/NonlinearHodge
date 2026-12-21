import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-!
# Vertical closedness under change of parameters

Pull back smooth coefficients using the vertical differential. Only
the first derivative has to preserve vertical vectors at the point of
interest. The second derivatives cancel by symmetry and skew symmetry.
-/

open scoped ContDiff
noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.VerticalForms

variable {B V C W : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

abbrev Coeff (B V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  B × V → V →L[ℝ] V →L[ℝ] ℝ

def Cyclic (A : Coeff B V) (x : B × V) : Prop :=
  ∀ i j k : V, fderiv ℝ A x (0,i) j k + fderiv ℝ A x (0,j) k i +
    fderiv ℝ A x (0,k) i j = 0

theorem cyclic_iff {A : Coeff B V} {s : B} {z : V} (ha : ContDiffAt ℝ ∞ A (s,z)) :
    Cyclic A (s,z) ↔
      let F := fun y => A (s,y)
      ContDiffAt ℝ ∞ F z ∧ ∀ i j k : V, fderiv ℝ F z i j k + fderiv ℝ F z j k i +
        fderiv ℝ F z k i j = 0 := by
  let p := fun y : V => (s,y)
  have hp : HasFDerivAt p (ContinuousLinearMap.inr ℝ B V) z :=
    (hasFDerivAt_const s z).prodMk (hasFDerivAt_id z)
  have hc : ContDiffAt ℝ ∞ (fun y => A (s,y)) z := ha.comp z (contDiffAt_const.prodMk contDiffAt_id)
  have hd := (ha.differentiableAt (by simp)).hasFDerivAt.comp z hp
  dsimp only
  rw [and_iff_right hc,show fderiv ℝ (fun y => A (s,y)) z = _ from hd.fderiv]
  rfl

variable (f : B × V → C × W) (A : Coeff C W)

def verticalD (x : B × V) : V →L[ℝ] W :=
  (ContinuousLinearMap.snd ℝ C W).comp
    ((fderiv ℝ f x).comp (ContinuousLinearMap.inr ℝ B V))

def pull (x : B × V) : V →L[ℝ] V →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ V W ℝ).flip (verticalD f x)).comp
    ((A (f x)).comp (verticalD f x))

theorem pull_apply (x : B × V) (i j : V) :
    pull f A x i j = A (f x) (verticalD f x i) (verticalD f x j) := rfl

variable {A f} {x : B × V}

theorem verticalD_smooth (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (verticalD f) x :=
  contDiffAt_const.clm_comp ((hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const)

theorem pull_smooth (hf : ContDiffAt ℝ ∞ f x) (ha : ContDiffAt ℝ ∞ A (f x)) :
    ContDiffAt ℝ ∞ (pull f A) x := by
  have h := verticalD_smooth hf
  exact ((ContinuousLinearMap.compL ℝ V W ℝ).flip.contDiff.contDiffAt.comp x h).clm_comp
    ((ha.comp x hf).clm_comp h)

private theorem second (hf : ContDiffAt ℝ ∞ f x) (i j : V) :
    fderiv ℝ (fun z => verticalD f z j) x (0,i) =
      fderiv ℝ (fun z => verticalD f z i) x (0,j) := by
  let p := ContinuousLinearMap.snd ℝ C W
  have eq (k : V) :
      fderiv ℝ (fun z => verticalD f z k) x =
        p.comp ((fderiv ℝ (fderiv ℝ f) x).flip (0,k)) := by
    have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have d := hd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : B),k) x)
    rw [ContinuousLinearMap.comp_zero,zero_add] at d
    exact (p.hasFDerivAt.comp x d).fderiv
  rw [eq,eq]
  exact congrArg p ((hf.isSymmSndFDerivAt (by simp)).eq (0,i) (0,j))

private theorem eval_derivative {A : Coeff B V} {x : B × V}
    (ha : DifferentiableAt ℝ A x) (i j k : V) :
    fderiv ℝ (fun z => A z j k) x (0,i) = fderiv ℝ A x (0,i) j k := by
  have d (v : V) : DifferentiableAt ℝ (fun _ : B × V => v) x := differentiableAt_const _
  rw [fderiv_clm_apply (ha.clm_apply (d j)) (d k), fderiv_clm_apply ha (d j)]
  simp

private theorem deriv_pull (hf : ContDiffAt ℝ ∞ f x) (ha : ContDiffAt ℝ ∞ A (f x))
    (i j k : V) :
    fderiv ℝ (pull f A) x (0,i) j k =
      A (f x) (verticalD f x j) (fderiv ℝ (fun z => verticalD f z k) x (0,i)) +
      (A (f x) (fderiv ℝ (fun z => verticalD f z j) x (0,i)) (verticalD f x k) +
        fderiv ℝ A (f x) (fderiv ℝ f x (0,i)) (verticalD f x j) (verticalD f x k)) := by
  have d := (ha.differentiableAt (by simp)).hasFDerivAt.comp x
    (hf.differentiableAt (by simp)).hasFDerivAt
  have da (a : V) := ((verticalD_smooth hf).clm_apply
    (contDiffAt_const (c := a))).differentiableAt (by simp)
  have e := ((d.clm_apply (da j).hasFDerivAt).clm_apply (da k).hasFDerivAt).fderiv
  rw [← eval_derivative ((pull_smooth hf ha).differentiableAt (by simp))]
  exact DFunLike.congr_fun e (0,i)

theorem pull_cyclic (hf : ContDiffAt ℝ ∞ f x) (ha : ContDiffAt ℝ ∞ A (f x))
    (hv : ∀ i : V, (fderiv ℝ f x (0,i)).1 = 0)
    (hs : ∀ i j, A (f x) i j = -A (f x) j i) (hc : Cyclic A (f x)) :
    Cyclic (pull f A) x := by
  intro i j k
  have d (a : V) : fderiv ℝ f x (0,a) = (0,verticalD f x a) :=
    Prod.ext (hv a) rfl
  rw [deriv_pull hf ha,deriv_pull hf ha,deriv_pull hf ha,d i,d j,d k,
    second hf k i,second hf j i,second hf k j,
    hs (verticalD f x i),hs (verticalD f x j),hs (verticalD f x k)]
  linarith only [hc (verticalD f x i) (verticalD f x j) (verticalD f x k)]

end NonlinearBKNMorphism.Subfibrations.VerticalForms
