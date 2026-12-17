import ComplexFiberBundle.Geometry.HodgeVariation.JointTangentSelection
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicFrameBounds
import ComplexFiberBundle.Geometry.HodgeVariation.CompactBarRestrictions
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J}



open Metric

/-- Bounds on the three principal derivatives. The conjugation in
the first two entries encodes the ordinary z derivative. -/
def first_bound (s : semiharmonicTriples P) (k : ι) (z : ℂ) (C : ℝ) : Prop :=
  (∃ d, ScalarBar (fun w => star (s.val.1 k w)) z d ∧ ‖d‖ ≤ C) ∧
  ∀ l : Fin (Module.finrank ℂ L),
    let ℓ := (Module.finBasis ℂ L).coord l
    (∃ d, ScalarBar (fun w => star (ℓ (s.val.2.1.val k w))) z d ∧ ‖d‖ ≤ C) ∧
      ∃ d, ScalarBar (fun w => ℓ (s.val.2.2.val k w)) z d ∧ ‖d‖ ≤ C

/-- Compact restriction for an arbitrary family of triples with
local bounds on exactly the three principal derivatives. -/
theorem compact_coefficients (V : Set (semiharmonicTriples P))
    (k : ι) (W : Set ℂ) (hw : W ⊆ (j.e k).target)
    (hW : ∃ z r, 0 < r ∧ W = closedBall z r)
    (hb : ∀ D : Set ℂ, IsCompact D → D ⊆ (j.e k).target →
      ∃ B : ℝ, ∀ s ∈ V, ∀ z ∈ D, unit_coeffs s k z B ∧ first_bound s k z B)
    (r : Row L) (U : Set (ContinuousMap W ℂ))
    (hu : ∀ u ∈ U, ∃ s ∈ V, ∀ t : W, value s k r t.val = u t) :
    IsCompact (closure U) := by
  obtain ⟨z,t,ht,rfl⟩ := hW
  obtain ⟨ε,hε,he⟩ := (isCompact_closedBall z t).exists_cthickening_subset_open
    (j.e k).open_target hw
  rw [cthickening_closedBall hε.le ht.le] at he
  obtain ⟨C,hC⟩ := hb _ (isCompact_closedBall _ _) he
  have hlt : t < ε + t := by linarith
  rcases r with _|⟨b,l⟩
  · apply compact_restrictions_conj (C := C) ht hlt
    intro u h
    obtain ⟨s,hs,hv⟩ := hu u h
    refine ⟨value s k none,hv,fun w hw => ⟨value_smooth _ _ _ _ (he hw),?_,?_⟩⟩
    · exact (hC s hs w hw).1.1
    · exact (hC s hs w hw).2.1
  · cases b
    · apply compact_restrictions_conj (C := C) ht hlt
      intro u h
      obtain ⟨s,hs,hv⟩ := hu u h
      refine ⟨value s k (some (false,l)),hv,
        fun w hw => ⟨value_smooth _ _ _ _ (he hw),?_,?_⟩⟩
      · exact (hC s hs w hw).1.2.1 l
      · exact ((hC s hs w hw).2.2 l).1
    · apply compact_restrictions (C := C) ht hlt
      intro u h
      obtain ⟨s,hs,hv⟩ := hu u h
      refine ⟨value s k (some (true,l)),hv,
        fun w hw => ⟨value_smooth _ _ _ _ (he hw),?_,?_⟩⟩
      · exact (hC s hs w hw).1.2.2 l
      · exact ((hC s hs w hw).2.2 l).2

variable {α : Type} [Fintype α] {W : α → Set ℂ} [∀ a, CompactSpace (W a)]
    (i : α → ι) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hc : ∀ x : X, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))

theorem readRows_bound (s : semiharmonicTriples P) (hs : ‖readRows P i hw s‖ ≤ 1)
    (a : α) (z : ℂ) (hz : z ∈ W a) : unit_coeffs s (i a) z 1 := by
  have he (r : Row L) : ‖value s (i a) r z‖ ≤ 1 :=
    (ContinuousMap.norm_coe_le_norm (readRows P i hw s a r) ⟨z,hz⟩).trans
      ((norm_le_pi_norm (readRows P i hw s a) r).trans
        ((norm_le_pi_norm (readRows P i hw s) a).trans hs))
  exact ⟨he none,fun l => he (some (false,l)),fun l => he (some (true,l))⟩

include hc hw in
theorem finite_classes_of_first_bound
    (hW : ∀ a, ∃ z r, 0 < r ∧ W a = closedBall z r)
    (β : JointTangent P →ₗ[ℂ] semiharmonicTriples P) (hβ : ∀ y, jointClass P (β y) = y)
    (hd : ∀ (k : ι) (D : Set ℂ), IsCompact D → D ⊆ (j.e k).target →
      ∀ B : ℝ, ∃ C : ℝ, ∀ y z, z ∈ D → unit_coeffs (β y) k z B →
        first_bound (β y) k z C) :
    FiniteDimensional ℂ (JointTangent P) := by
  have hc' : ∀ x : X, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ W a := by
    intro x
    obtain ⟨a,h,h'⟩ := hc x
    exact ⟨a,h,interior_subset h'⟩
  let V := {s | ∃ y, ‖readRows P i hw (β y)‖ ≤ 1 ∧ β y = s}
  apply finite_classes_of_restrictions i hw hc' β hβ
  intro a r
  apply compact_coefficients V (i a) _ (hw a) (hW a)
  · intro D hD hk
    obtain ⟨B,hB⟩ := compact_bound P i W hc (i a) D hD hk
    obtain ⟨C,hC⟩ := hd (i a) D hD hk B
    refine ⟨max B C,?_⟩
    rintro _ ⟨y,hy,rfl⟩ z hz
    have hv := hB _ (readRows_bound i hw (β y) hy) z hz
    obtain ⟨⟨d,hd,hc⟩,h⟩ := hC y z hz hv
    refine ⟨hv.mono (le_max_left _ _),⟨d,hd,hc.trans (le_max_right _ _)⟩,fun l => ?_⟩
    obtain ⟨⟨d',hd',hc'⟩,e,he,he'⟩ := h l
    exact ⟨⟨d',hd',hc'.trans (le_max_right _ _)⟩,e,he,he'.trans (le_max_right _ _)⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨β y,⟨y,hy,rfl⟩,fun _ => rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
