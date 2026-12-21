import NonlinearBKNMorphism.Analysis.Vanishing.VectorWeitzenbock

/-!
# Construction of the Chern connection in a unitary gauge

Write J for the matrix taking holomorphic coordinates to unitary ones.
The antiholomorphic part T of dJ J⁻¹ fixes the (0,1) part of the connection
to be −T. The metric connection T† − T has this prescribed part.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Complex ChernLu Chern
open scoped ContDiff

namespace Metric

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (J : E → W ≃L[ℂ] W) {x : E}

local notation "EndC" => W →L[ℂ] W

def matrix (x : E) : EndC := (J x).toContinuousLinearMap

/-- Right logarithmic derivative. -/
def right (x : E) : E →L[ℝ] EndC :=
  ((ContinuousLinearMap.mul ℝ (EndC)).flip (J x).symm.toContinuousLinearMap).comp
    (fderiv ℝ (matrix J) x)

def anti (x : E) : E →L[ℝ] EndC :=
  (2 : ℂ)⁻¹ • (right J x + I • (right J x).comp (I • ContinuousLinearMap.id ℝ E))

theorem anti_apply (v : E) :
    anti J x v = (2 : ℂ)⁻¹ • (right J x v + I • right J x (I • v)) := rfl

theorem anti_I (v : E) : anti J x (I • v) = -I • anti J x v := by
  rw [anti_apply, anti_apply, smul_smul I I, I_mul_I, neg_one_smul, map_neg]
  rw [smul_comm (-I), smul_add (-I), smul_smul (-I) I, neg_mul, I_mul_I, neg_neg, one_smul,
    neg_smul, smul_neg, add_comm (right J x (I • v))]

theorem real_smooth (h : ContDiffAt ℝ ∞ (matrix J) x) :
    ContDiffAt ℝ ∞ (realMatrix J) x :=
  (ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ).contDiff.contDiffAt.comp x h

theorem right_apply (h : DifferentiableAt ℝ (matrix J) x) (v : E) (a : W) :
    right J x v (J x a) = fderiv ℝ (realMatrix J) x v a := by
  let L := ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ
  have he : HasFDerivAt (realMatrix J) (L.comp (fderiv ℝ (matrix J) x)) x :=
    L.hasFDerivAt.comp x h.hasFDerivAt
  rw [he.fderiv]
  change fderiv ℝ (matrix J) x v ((J x).symm (J x a)) = fderiv ℝ (matrix J) x v a
  rw [(J x).symm_apply_apply]

variable [CompleteSpace W]

/-- Chern connection matrix in unitary coordinates. -/
def connection : OneForm E W := fun x =>
  (ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ).comp
    (((starL' ℝ : (EndC) ≃L[ℝ] (EndC)).toContinuousLinearMap.comp (anti J x)) - anti J x)

theorem connection_apply (v : E) (a : W) :
    connection J x v a = (star (anti J x v)) a - anti J x v a := rfl

theorem chern (h : DifferentiableAt ℝ (matrix J) x) :
    At J (fun v a => connection J x v a) x := by
  refine ⟨(ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ).differentiableAt.comp x h, ?_, ?_⟩
  · intro v a b
    change inner ℂ (ContinuousLinearMap.adjoint (anti J x v) a - anti J x v a) b +
      inner ℂ a (ContinuousLinearMap.adjoint (anti J x v) b - anti J x v b) = 0
    rw [inner_sub_left, inner_sub_right, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right]
    abel
  intro v a
  simp only [column, connection_apply, anti_I, star_smul, Complex.star_def,
    map_neg, conj_I, neg_neg, _root_.smul_apply]
  rw [← right_apply J h, ← right_apply J h]
  generalize (star (anti J x v)) (J x a) = b
  rw [anti_apply]
  simp only [_root_.smul_apply, _root_.add_apply]
  match_scalars <;> ring_nf
  rw [I_sq]
  norm_num

theorem right_smooth (h : ContDiffAt ℝ ∞ (matrix J) x) : ContDiffAt ℝ ∞ (right J) x := by
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (matrix J x) :=
    (contDiffAt_map_inverse (n := ∞) (J x)).restrict_scalars ℝ
  have hs : ContDiffAt ℝ ∞ (fun y => (J y).symm.toContinuousLinearMap) x := by
    refine (hi.comp x h).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    change (J y).symm.toContinuousLinearMap = ContinuousLinearMap.inverse (J y).toContinuousLinearMap
    rw [ContinuousLinearMap.inverse_equiv]
  exact ((ContinuousLinearMap.mul ℝ (EndC)).flip.contDiff.contDiffAt.comp x hs).clm_comp
    (h.fderiv_right (m := ∞) (by simp))

theorem anti_smooth (h : ContDiffAt ℝ ∞ (matrix J) x) : ContDiffAt ℝ ∞ (anti J) x := by
  have hr := right_smooth J h
  exact (contDiffAt_const (c := (2 : ℂ)⁻¹)).smul
    (hr.add ((contDiffAt_const (c := I)).smul (hr.clm_comp contDiffAt_const)))

theorem smooth (h : ContDiffAt ℝ ∞ (matrix J) x) : ContDiffAt ℝ ∞ (connection J) x := by
  have ha := anti_smooth J h
  exact contDiffAt_const.clm_comp ((contDiffAt_const.clm_comp ha).sub ha)

end Metric

end NonlinearBKNMorphism.Vanishing.Vector
