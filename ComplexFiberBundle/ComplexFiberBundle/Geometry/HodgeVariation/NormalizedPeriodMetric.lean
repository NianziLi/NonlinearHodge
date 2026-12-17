import ComplexFiberBundle.Geometry.HodgeVariation.SiegelHodgeStructure

/-!
# The Jacobian cotangent metric in symplectic period columns

The two summands of the logarithmic metric give respectively the inverse
imaginary block on the abelian variety and the imaginary block on its
cotangent fiber. In the same coordinates the quadratic potential is
exactly the squared norm of the cotangent component.
-/

noncomputable section
open NzLean.VariationNonabelianHodgeStructure.PeriodRestriction619
namespace NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {k : ℕ}
local notation "R" => (Fin k → ℝ)
local notation "H" => (R × R)
local notation "C" => Coordinates R
local notation "L" => FamilyEnd k
local notation "Form" => (H →L[ℝ] H →L[ℝ] ℝ)
local notation "D" => realDot k

variable (X : FamilyEnd k) (Y : (FamilyEnd k)ˣ) (hs : IsSiegel X Y)


include hs in
theorem normalized_real_metric (u v : C) :
    standardPair (J X Y (re (logCoord X Y u))) (re (logCoord X Y v)) =
      D ((Y⁻¹).val u.1.1) v.1.1 + D ((Y⁻¹).val u.1.2) v.1.2 := by
  have hi (a b : R) : D ((Y⁻¹).val a) b = D a ((Y⁻¹).val b) := by
    have h : D (Y.val ((Y⁻¹).val a)) ((Y⁻¹).val b) =
        D ((Y⁻¹).val a) (Y.val ((Y⁻¹).val b)) := hs.2.1 _ _
    rwa [val_inv,val_inv,eq_comm] at h
  rw [← log_re_B]
  change D ((Y⁻¹).val u.1.1) (v.1.1 - X ((Y⁻¹).val v.1.2)) -
    D (-u.1.2 - X ((Y⁻¹).val u.1.1)) ((Y⁻¹).val v.1.2) = _
  rw [map_sub,map_sub,sub_apply,map_neg,neg_apply,hs.1,hi u.1.2]
  ring

include hs in
theorem normalized_imaginary_metric (u v : C) :
    standardPair (J X Y (im (logCoord X Y u))) (im (logCoord X Y v)) =
      D (Y.val u.2.1) v.2.1 + D (Y.val u.2.2) v.2.2 := by
  have hy (a b : R) : D (Y.val a) b = D a (Y.val b) := hs.2.1 a b
  rw [← neg_neg (J X Y _),← log_im_B]
  change D (- - (-u.2.2)) (X v.2.1 - Y.val v.2.2) -
    D (-(X (-u.2.2) - Y.val u.2.1)) (-v.2.1) = _
  simp only [map_neg,map_sub,neg_apply,sub_apply,neg_neg]
  rw [hs.1,hy u.2.2]
  ring

/-- Apply the same real marking to the two parts of a complex logarithm. -/
def normalizeLog (T : H ≃ₗ[ℝ] H) (v : C) : C := join (T (re v)) (T (im v))

/-- Pull normalized logarithms back to the corresponding cotangent coordinates. -/
def normalizeCotangent (T : H ≃ₗ[ℝ] H) (P : L) (W : Lˣ) (v : C) : C :=
  (logCoord P W).symm (normalizeLog T (logCoord X Y v))

variable (Q : (Vec k × Vec k) →L[ℝ] (Vec k × Vec k) →L[ℝ] ℝ)
    (T : (Vec k × Vec k) ≃ₗ[ℝ] (Vec k × Vec k)) (P : FamilyEnd k) (W : (FamilyEnd k)ˣ)
  (hS : ∀ v w, Q v w = standardPair (T v) (T w))
  (hJ : ∀ v, T (J X Y v) = J P W (T v))
  (hP : IsSiegel P W)

include hS hJ hP in
theorem metric_in_normalized_periods (u v : C) :
    metric X Y Q u v = polarizedMetric (imagAut W) (normalizeCotangent X Y T P W u)
      (normalizeCotangent X Y T P W v) ∧
    hodge X Y Q (im (logCoord X Y u)) (im (logCoord X Y u)) =
      fiberPotential D (imagAut W) (normalizeCotangent X Y T P W u) := by
  have hn (v : C) : logCoord P W (normalizeCotangent X Y T P W v) =
      normalizeLog T (logCoord X Y v) := by rw [normalizeCotangent,LinearEquiv.apply_symm_apply]
  have hr := normalized_real_metric P W hP (normalizeCotangent X Y T P W u)
    (normalizeCotangent X Y T P W v)
  have hi (v : C) := normalized_imaginary_metric P W hP (normalizeCotangent X Y T P W u)
    (normalizeCotangent X Y T P W v)
  have hh (a b : H) : standardPair (J P W (T a)) (T b) = hodge X Y Q a b := by
    rw [← hJ,← hS]
    rfl
  simp only [hn,normalizeLog,re_join,im_join,hh] at hr hi
  refine ⟨?_,hi u⟩
  rw [metric,logMetric,hr,hi,← add_assoc]
  rfl

end NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
end
