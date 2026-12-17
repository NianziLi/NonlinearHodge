import ComplexFiberBundle.Geometry.HodgeVariation.NormalizedPeriodMetric
import ComplexFiberBundle.Geometry.HodgeVariation.RealPeriodSum

/-!
# Identification of the rank one Hitchin metric

The columns of actual periods on paired generators supply both the
normalized coordinates and their symplectic form. Swapping the two
halves if necessary realizes the sign fixed by positivity. The period
matrix, metric and potential in these coordinates are determined by
the polarized complex structure.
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

variable {Γ : Type*} (e : Fin k × Bool → Γ)
  (u : (Vec k × Vec k) →ₗ[ℝ] (Γ → ℝ))

/-- The two halves of the periods, in the selected order. -/
def edgeColumns (b : Bool) : H →ₗ[ℝ] H where
  toFun x := (fun i => u x (e (i,b)),fun i => u x (e (i,!b)))
  map_add' x y := by ext <;> simp
  map_smul' a x := by ext <;> simp

theorem edgeColumns_pair (x y : H) :
    standardPair (edgeColumns e u false x) (edgeColumns e u false y) = realPair e u x y ∧
    standardPair (edgeColumns e u true x) (edgeColumns e u true y) = -realPair e u x y := by
  have dot (a b : R) : D a b = ∑ i, a i * b i := by simp [realDot,coordinate]
  simp only [standardPair,dot,realPair_apply,Finset.sum_sub_distrib]
  change _ = _ ∧ _ = -(_ - _)
  rw [neg_sub]
  exact ⟨rfl,rfl⟩

/-- Both the metric and its potential agree with the normalized
cotangent formulas, after evaluating on a single ordered marking. -/
def IsNormalizedHitchin (X : L) (Y : Lˣ) (Q : Form) : Prop :=
  ∃ (b : Bool) (T : H ≃ₗ[ℝ] H) (P : L) (W : Lˣ),
    (∀ v, T v = edgeColumns e u b v) ∧ (∀ v w, Q v w = standardPair (T v) (T w)) ∧
    IsSiegel P W ∧ (∀ v, T (J X Y v) = J P W (T v)) ∧
    ∀ v w, metric X Y Q v w = polarizedMetric (imagAut W) (normalizeCotangent X Y T P W v)
      (normalizeCotangent X Y T P W w) ∧
      hodge X Y Q (im (logCoord X Y v)) (im (logCoord X Y v)) =
        fiberPotential D (imagAut W) (normalizeCotangent X Y T P W v)

theorem normalized_hitchin (X : L) (Y : Lˣ) (Q : Form)
    (hs : Q = realPair e u ∨ Q = -realPair e u) (hc : Compatible Q X Y) :
    IsNormalizedHitchin e u X Y Q := by
  obtain ⟨b,hb⟩ : ∃ b : Bool, ∀ v w, Q v w =
      standardPair (edgeColumns e u b v) (edgeColumns e u b w) := by
    rcases hs with rfl | rfl
    · exact ⟨false,fun v w => (edgeColumns_pair e u v w).1.symm⟩
    · exact ⟨true,fun v w => (edgeColumns_pair e u v w).2.symm⟩
  have hin : Function.Injective (edgeColumns e u b) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra h
    have hp := hc.pos v h
    rw [hb,hv] at hp
    simp [standardPair] at hp
  let T : H ≃ₗ[ℝ] H := LinearEquiv.ofBijective (edgeColumns e u b)
    ⟨hin,(LinearMap.injective_iff_surjective (f := edgeColumns e u b)).mp hin⟩
  have he (v w : H) : Q v w = standardPair (T v) (T w) := hb v w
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
  exact ⟨b,T,P,W,fun _ => rfl,he,hP,hJ,metric_in_normalized_periods X Y Q T P W he hJ hP⟩

end NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
end
