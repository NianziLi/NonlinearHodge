import ComplexFiberBundle.Geometry.HodgeVariation.ComplexPeriodFrame
import ComplexFiberBundle.Geometry.HodgeVariation.RealProjection

noncomputable section
open Filter Topology
open NonlinearHodge.PaperGeometry.PeriodCoordinates
open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts

namespace ComplexFiberBundle.Geometry.PeriodMaps.CurveRank

variable {k : ℕ}
local notation "R" => (Fin k → ℝ)
local notation "H" => (R × R)
local notation "C" => Coordinates R
local notation "L" => FamilyEnd k

variable (X : FamilyEnd k) (Y : (FamilyEnd k)ˣ) (X' : FamilyEnd k) (Y' : (FamilyEnd k)ˣ)
    (T : ((Fin k → ℝ) × (Fin k → ℝ)) ≃L[ℝ] ((Fin k → ℝ) × (Fin k → ℝ)))

def realVector (u : H) : Two k :=
  (fun i => (u.1 i : ℂ), fun i => (u.2 i : ℂ))

theorem split_real (z : Two k) :
    z = realVector (re (complexCotangentEquiv.symm z)) +
      Complex.I • realVector (im (complexCotangentEquiv.symm z)) := by
  apply Prod.ext <;> funext i <;> apply Complex.ext <;> simp [realVector] <;> rfl

theorem proj_split (M : MarkedPeriodMatrix k) (z : Two k) :
    proj M z = realProj M (re (complexCotangentEquiv.symm z)) +
      Complex.I • realProj M (im (complexCotangentEquiv.symm z)) := by
  let r := re (complexCotangentEquiv.symm z)
  let u := im (complexCotangentEquiv.symm z)
  have he (a b : Two k) : proj M (a + Complex.I • b) = proj M a + Complex.I • proj M b := by
    simp only [proj,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      map_add,map_smul,smul_add]
    abel
  exact (congrArg (proj M) (split_real z)).trans (he (realVector r) (realVector u))

theorem realProj_add (M : MarkedPeriodMatrix k) (u v : H) :
    realProj M (u+v) = realProj M u + realProj M v := by
  have he : realVector (u+v) = realVector u + realVector v := by
    apply Prod.ext <;> funext i <;> simp [realVector]
  change proj M (realVector (u+v)) = proj M (realVector u) + proj M (realVector v)
  rw [he]
  simp only [proj,Prod.fst_add,Prod.snd_add,map_add]
  abel

variable (M M' : MarkedPeriodMatrix k) (hX : X = (periodMatrixParts M).1)
    (hY : Y.val = (periodMatrixParts M).2) (hX' : X' = (periodMatrixParts M').1)
    (hY' : Y'.val = (periodMatrixParts M').2)

include hX hY in
theorem real_lift (z : Two k) (p : Fin k → ℂ) :
    re (logCoord X Y (complexCotangentEquiv.symm (proj M z,p))) =
      re (complexCotangentEquiv.symm z) + J X Y (im (complexCotangentEquiv.symm z)) := by
  have hi : Function.Injective (realProj M) := by
    intro a b h
    rw [realProj_eq M X Y hX hY,realProj_eq M X Y hX hY] at h
    apply project_injective X Y
    apply Prod.ext
    · exact funext fun i => congrArg Complex.re (congrFun h i)
    · exact funext fun i => congrArg Complex.im (congrFun h i)
  have e (w : C) : realProj M (re (logCoord X Y w)) = complexCoordinate w.1 := by
    rw [realProj_eq M X Y hX hY]
    change complexCoordinate (w.1.1 - X ((Y⁻¹).val w.1.2) + X ((Y⁻¹).val w.1.2),
      Y.val ((Y⁻¹).val w.1.2)) = _
    rw [sub_add_cancel,val_inv]
  apply hi
  rw [e,realProj_add,realProj_J M X Y hX hY]
  change proj M z = _
  exact proj_split M z

include hX hY in
theorem imaginary_lift (q p : Fin k → ℂ) :
    im (logCoord X Y (complexCotangentEquiv.symm (q,p))) =
      (-2:ℝ) • im (complexCotangentEquiv.symm (incl M p)) := by
  have hr (i : Fin k) : (mat M p i).re =
      X (fun j => (p j).re) i - Y.val (fun j => (p j).im) i := by
    simp [mat_apply,Matrix.mulVec,dotProduct,hX,hY,periodMatrixParts,
      matrixCoefficientPart,Complex.re_sum,Complex.mul_re,Finset.sum_sub_distrib]
  apply Prod.ext <;> funext i
  · change -(p i).re = -2 * (scale * p i).im
    simp [scale,Complex.mul_im]
  · change X (fun j => (p j).re) i - Y.val (fun j => (p j).im) i =
      -2 * (-(scale * mat M p i)).im
    rw [← hr]
    simp [scale,Complex.mul_im]

include hX hY hX' hY' in
theorem dolFrame_proj_incl (hJ : ∀ v, T (J X Y v) = J X' Y' (T v))
    (z : Two k) (p p' : Fin k → ℂ)
    (hp : logFrame T (incl M p) = incl M' p') :
    dolFrame X Y X' Y' T (proj M z,p) = (proj M' (logFrame T z),p') := by
  apply complexCotangentEquiv.symm.injective
  rw [dolFrame_apply]
  apply (logCoord X' Y').injective
  rw [frame_log]
  apply parts_ext
  · rw [re_logs,real_lift X Y M hX hY,real_lift X' Y' M' hX' hY',
      logFrame_apply,re_join,im_join,map_add,hJ]
  · rw [im_logs,imaginary_lift X Y M hX hY,imaginary_lift X' Y' M' hX' hY',
      ← hp,logFrame_apply,im_join,map_smul]

include hX hY in
theorem real_inclusion (p : Fin k → ℂ) :
    re (complexCotangentEquiv.symm (incl M p)) =
      -J X Y (im (complexCotangentEquiv.symm (incl M p))) := by
  have h := real_lift X Y M hX hY (incl M p) 0
  have hz : proj M (incl M p) = 0 := by simp [proj,incl]
  rw [hz,show ((0,0) : Two k) = 0 from rfl,map_zero,map_zero,map_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/- Both components of the transformed Dolbeault point are determined
by the complexified flat frame, with no choice of new kernel coordinate. -/
include hX hY hX' hY' in
theorem dolFrame_components (hJ : ∀ v, T (J X Y v) = J X' Y' (T v))
    (z : Two k) (p : Fin k → ℂ) :
    let w := dolFrame X Y X' Y' T (proj M z,p)
    w.1 = proj M' (logFrame T z) ∧ incl M' w.2 = logFrame T (incl M p) := by
  intro w
  have hi : im (complexCotangentEquiv.symm (incl M' w.2)) =
      T (im (complexCotangentEquiv.symm (incl M p))) := by
    have e : im (logCoord X' Y' (complexCotangentEquiv.symm (w.1,w.2))) =
        T (im (logCoord X Y (complexCotangentEquiv.symm (proj M z,p)))) := by
      rw [Prod.mk.eta]
      unfold w
      rw [dolFrame_apply,frame_log,im_logs]
    rw [imaginary_lift X' Y' M' hX' hY',imaginary_lift X Y M hX hY,map_smul] at e
    exact smul_right_injective _ (by norm_num : (-2:ℝ) ≠ 0) e
  have hp : incl M' w.2 = logFrame T (incl M p) := by
    apply complexCotangentEquiv.symm.injective
    rw [logFrame_apply]
    apply parts_ext
    · rw [re_join,real_inclusion X' Y' M' hX' hY',real_inclusion X Y M hX hY,
        hi,map_neg,hJ]
    · exact hi
  exact ⟨congrArg Prod.fst (dolFrame_proj_incl X Y X' Y' T M M' hX hY hX' hY'
    hJ z p w.2 hp.symm),hp⟩

end ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
end
