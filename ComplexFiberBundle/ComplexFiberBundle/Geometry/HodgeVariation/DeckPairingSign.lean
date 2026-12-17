import ComplexFiberBundle.Geometry.HodgeVariation.RelatorMultiplicity
import ComplexFiberBundle.Geometry.HodgeVariation.AutomorphicPeriod

/-!
# Independence of the marked covering

Compare any two simply connected deck presentations of the same
surface. A lift of the identity gives an integral multiplier for
the alternating form. The reverse comparison makes this multiplier
a unit as soon as the form is nonzero.
-/
open Function NonlinearHodge.PaperGeometry.Suspension
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
open ComplexFiberBundle.Geometry.PeriodMaps.Automorphic
noncomputable section
open NzLean.HolomorphicConnections.PolygonEdgePresentation
namespace ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {Y C D Γ Λ : Type} [TopologicalSpace Y] [TopologicalSpace C] [TopologicalSpace D]
    [Group Γ] [Group Λ] [MulAction Γ C] [MulAction Λ D]
    [LocallyPathConnectedSpace Y] [SimplyConnectedSpace C] [SimplyConnectedSpace D]
    (P : DeckCover Y C Γ) (N : DeckCover Y D Λ)

omit [SimplyConnectedSpace D] in
theorem equivariant_comparison (onto' : Surjective N.p) :
    ∃ (F : C → D) (_ : Continuous F) (φ : Γ →* Λ),
      (∀ x, N.p (F x) = P.p x) ∧ ∀ (g : Γ) x, F (g • x) = φ g • F x := by
  let _ : LocallyPathConnectedSpace C := locPathConnected_of_covering P.cover
  let a := Classical.arbitrary C
  obtain ⟨b,hb⟩ := onto' (P.p a)
  obtain ⟨F,⟨_,hF⟩,_⟩ :=
    N.cover.existsUnique_continuousMap_lifts ⟨P.p,P.cover.continuous⟩ a b hb
  have he (x : C) : N.p (F x) = P.p x := congrFun hF x
  have same (g : Γ) : N.p (F a) = N.p (F (g • a)) := by rw [he,he,P.over_base]
  choose φ hφ using fun g : Γ => (N.fiber _ _ (same g)).exists
  have eq (g : Γ) (x : C) : F (g • x) = φ g • F x := by
    have h := N.cover.eq_of_comp_eq (F.continuous.comp (P.cont g))
      ((N.cont (φ g)).comp F.continuous) (by
        funext t
        change N.p (F (g • t)) = N.p (φ g • F t)
        rw [he,P.over_base,N.over_base,he]) a (hφ g).symm
    exact congrFun h x
  let ψ : Γ →* Λ := {
    toFun := φ
    map_one' := (N.fiber _ _ (same 1)).unique (hφ 1) (by rw [one_smul,one_smul])
    map_mul' := fun g h => (N.fiber _ _ (same (g*h))).unique (hφ _) (by
      rw [mul_smul,mul_smul,eq g,eq h]) }
  exact ⟨F,F.continuous,ψ,he,eq⟩

omit [LocallyPathConnectedSpace Y] in
private theorem pull_identity (z : TopOne Y) : pull id continuous_id z = z := by
  obtain ⟨p,rfl⟩ := exists_code _ z
  change cls _ (pullCode id continuous_id p) = _
  apply cls_ext
  intro x y
  rfl

theorem cover_period_comparison (onto' : Surjective N.p) :
    ∃ φ : Γ →* Λ, ∀ z : TopOne Y, P.period z = N.period z ∘ φ := by
  obtain ⟨F,hF,ψ,he,eq⟩ := equivariant_comparison P N onto'
  refine ⟨ψ,fun z => ?_⟩
  funext g
  have h := P.period_pull N id continuous_id F hF he ψ eq z g
  rw [pull_identity] at h
  exact h

variable {k l : ℕ} (M : (FreeGroup (Letter k) ⧸ normalRelator k) ≃* Γ)
    (L : (FreeGroup (Letter l) ⧸ normalRelator l) ≃* Λ)

theorem deck_pairing_multiple (onto' : Surjective N.p) :
    ∃ n : ℤ, ∀ z w : TopOne Y,
      S M (P.period z) (P.period w) = (n : ℂ) * S L (N.period z) (N.period w) := by
  obtain ⟨φ,hφ⟩ := cover_period_comparison P N onto'
  obtain ⟨n,hn⟩ := period_multiplicity M L φ
  refine ⟨n,fun z w => ?_⟩
  rw [hφ,hφ]
  exact hn _ _ (N.period_mul z) (N.period_mul w)

theorem deck_pairing_sign (onto : Surjective P.p) (onto' : Surjective N.p) :
    (∀ z w : TopOne Y, S M (P.period z) (P.period w) = S L (N.period z) (N.period w)) ∨
    (∀ z w : TopOne Y, S M (P.period z) (P.period w) = -S L (N.period z) (N.period w)) := by
  obtain ⟨n,hn⟩ := deck_pairing_multiple P N M L onto'
  obtain ⟨m,hm⟩ := deck_pairing_multiple N P L M onto
  by_cases he : ∀ z w : TopOne Y, S M (P.period z) (P.period w) = 0
  · left
    intro z w
    rw [hm,he,mul_zero]
  push Not at he
  obtain ⟨z,w,h⟩ := he
  have hu : (n : ℂ) * (m : ℂ) = 1 := by
    apply mul_right_cancel₀ h
    rw [mul_assoc,← hm,← hn,one_mul]
  have hu' : n*m = 1 := by exact_mod_cast hu
  have u : IsUnit n := ⟨⟨n,m,hu',by rwa [mul_comm]⟩,rfl⟩
  rcases Int.isUnit_iff.mp u with hn' | hn'
  · left
    intro z w
    rw [hn,hn',Int.cast_one,one_mul]
  · right
    intro z w
    rw [hn,hn',Int.cast_neg,Int.cast_one,neg_one_mul]

end ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
end
