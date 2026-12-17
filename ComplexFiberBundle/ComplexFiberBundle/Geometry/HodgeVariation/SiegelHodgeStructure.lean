import ComplexFiberBundle.Geometry.HodgeVariation.PolarizedPeriodMetric
import ComplexFiberBundle.Geometry.PeriodMaps.RestrictionOfPeriodForm

/-!
# Siegel coordinates of a positive polarized complex structure

Recover the real and imaginary parts of a normalized period matrix from
the complex structure on pairs of real periods. Its upper right block is
positive definite. The square of the complex structure then determines
the bottom row, while polarization forces the symmetry of both parts.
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

/-- The alternating form in normalized pairs of periods. -/
def standardPair (v w : H) : ℝ := D v.1 w.2 - D v.2 w.1

theorem dot_swap (x y : R) : D x y = D y x := by
  simp [realDot,coordinate,mul_comm]

private theorem normalized_siegel (X : L) (Y : Lˣ)
    (hs : ∀ v w : H, standardPair (J X Y v) w = standardPair (J X Y w) v)
    (hp : ∀ v : H, v ≠ 0 → 0 < standardPair (J X Y v) v) : IsSiegel X Y := by
  have h₁ (u : R) : J X Y (u,-X u) = (0,-Y.val u) := by simp [J_apply]
  have h₂ (u : R) : J X Y (0,Y.val u) = (u,-X u) := by simp [J_apply,inv_val]
  refine ⟨?_,?_,?_⟩
  · intro u v
    have h := hs (u,-X u) (0,Y.val v)
    rw [h₁,h₂] at h
    simp [standardPair] at h
    rw [dot_swap (X u),dot_swap u]
    linarith
  · intro u v
    have h := hs (0,Y.val u) (0,Y.val v)
    rw [h₂,h₂] at h
    simp [standardPair] at h
    change D (Y.val u) v = D u (Y.val v)
    rw [dot_swap (Y.val u),h]
  · intro u hu
    have hy : (0,Y.val u) ≠ (0 : H) := by
      intro hz
      apply hu
      have h : Y.val u = 0 := congrArg Prod.snd hz
      rw [← inv_val Y u,h,map_zero]
    have h := hp _ hy
    rw [h₂] at h
    change 0 < D (Y.val u) u
    rw [dot_swap]
    simpa [standardPair] using h

theorem siegel_of_structure (K : H →L[ℝ] H) (hsq : ∀ v, K (K v) = -v)
    (hs : ∀ v w : H, standardPair (K v) w = standardPair (K w) v)
    (hp : ∀ v : H, v ≠ 0 → 0 < standardPair (K v) v) :
    ∃ (X : L) (Y : Lˣ), IsSiegel X Y ∧ K = J X Y := by
  let U : L := ((ContinuousLinearMap.fst ℝ R R).comp K).comp
    (ContinuousLinearMap.inl ℝ R R)
  let V : L := ((ContinuousLinearMap.fst ℝ R R).comp K).comp
    (ContinuousLinearMap.inr ℝ R R)
  have hin : Function.Injective V := by
    apply (injective_iff_map_eq_zero V).mpr
    intro t ht
    by_contra hn
    have hp' := hp (0,t) (fun he => hn (congrArg Prod.snd he))
    change 0 < D (V t) t - D (K (0,t)).2 0 at hp'
    simp [ht] at hp'
  obtain ⟨W,hw⟩ := ContinuousLinearMap.isUnit_iff_bijective.mpr
    (show Function.Bijective V from ⟨hin,
      (LinearMap.injective_iff_surjective (f := V.toLinearMap)).mp hin⟩)
  let Y : Lˣ := W⁻¹
  have hY : (Y⁻¹).val = V := by unfold Y; rw [inv_inv,hw]
  let X : L := Y.val.comp U
  have fst (v : H) : (K v).1 = (Y⁻¹).val (v.2 + X v.1) := by
    have hh : (K v).1 = U v.1 + V v.2 := by
      change (K v).1 = (K (v.1,0) + K (0,v.2)).1
      rw [← map_add,show (v.1,0) + (0,v.2) = v by simp]
    change (K v).1 = (Y⁻¹).val (v.2 + Y.val (U v.1))
    rw [map_add,inv_val,hh,hY,add_comm]
  have snd (v : H) : (K v).2 = -(Y.val v.1 + X (K v).1) := by
    have hh := congrArg Y.val (fst (K v))
    rw [hsq,Prod.fst_neg,map_neg,val_inv] at hh
    rw [neg_add]
    exact eq_sub_of_add_eq (by rw [← hh] : (K v).2 + X (K v).1 = -Y.val v.1)
  have hK : K = J X Y := by
    apply ContinuousLinearMap.ext
    intro v
    rw [J_apply,← fst]
    exact Prod.ext rfl (snd v)
  refine ⟨X,Y,normalized_siegel X Y ?_ ?_,hK⟩
  · rwa [← hK]
  · rwa [← hK]

end NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
end
