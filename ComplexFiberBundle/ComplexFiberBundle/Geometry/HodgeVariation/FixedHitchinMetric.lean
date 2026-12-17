import ComplexFiberBundle.Geometry.HodgeVariation.NormalizedHitchin
import ComplexFiberBundle.Geometry.HodgeVariation.FrameTwist
/-! Keep the same symplectic period basis on the whole family chart. -/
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
variable (X : FamilyEnd k) (Y : (FamilyEnd k)ˣ)
    (Q : (Vec k × Vec k) →L[ℝ] (Vec k × Vec k) →L[ℝ] ℝ)
    (T : (Vec k × Vec k) ≃ₗ[ℝ] (Vec k × Vec k))

/-- Equivalence with the Jacobian cotangent formula for the given
symplectic basis, including both vertical structures and the twist. -/
def HitchinInBasis : Prop :=
  ∃ (P : L) (W : Lˣ), IsSiegel P W ∧
    (∀ v, T (J X Y v) = J P W (T v)) ∧
    let F := frame X Y P W T.toContinuousLinearEquiv
    (∀ v w, metric X Y Q v w = polarizedMetric (imagAut W) (F v) (F w) ∧
      hodge X Y Q (im (logCoord X Y v)) (im (logCoord X Y v)) =
        fiberPotential (realDot k) (imagAut W) (F v)) ∧
    (∀ v, F (A Y v) = A W (F v)) ∧
    (∀ v, F (B v) = B (F v)) ∧
    (∀ v, F (beta Y v) = beta W (F v))

theorem hitchin_in_basis (he : ∀ v w, Q v w = standardPair (T v) (T w))
    (hc : Compatible Q X Y) : HitchinInBasis X Y Q T := by
  let K := T.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((J X Y).comp T.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have ht (v : H) : K (T v) = T (J X Y v) := by
    change T (J X Y (T.symm (T v))) = _
    rw [LinearEquiv.symm_apply_apply]
  have sq (v : H) : K (K v) = -v := by
    obtain ⟨v,rfl⟩ := T.surjective v
    rw [ht,ht,J_sq,map_neg]
  have sym (v w : H) : standardPair (K v) w = standardPair (K w) v := by
    obtain ⟨v,rfl⟩ := T.surjective v
    obtain ⟨w,rfl⟩ := T.surjective w
    rw [ht,ht,← he,← he,hc.symm]
  have pos (v : H) (hv : v ≠ 0) : 0 < standardPair (K v) v := by
    obtain ⟨v,rfl⟩ := T.surjective v
    rw [ht,← he]
    exact hc.pos v (fun h => hv (by rw [h,map_zero]))
  obtain ⟨P,W,hP,hK⟩ := siegel_of_structure K sq sym pos
  have hJ (v : H) : T (J X Y v) = J P W (T v) := by rw [← ht,hK]
  exact ⟨P,W,hP,hJ,metric_in_normalized_periods X Y Q T P W he hJ hP,
    frame_A X Y P W T.toContinuousLinearEquiv,
    frame_B X Y P W T.toContinuousLinearEquiv hJ,
    frame_beta X Y P W T.toContinuousLinearEquiv hJ⟩

end NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
end