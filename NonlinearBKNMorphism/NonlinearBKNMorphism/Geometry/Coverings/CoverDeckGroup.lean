import NonlinearBKNMorphism.Geometry.Suspension.SuspensionRepresentation

/-! # Recovery of the original fundamental-group representation -/

noncomputable section
open CategoryTheory

namespace NonlinearHodge.PaperGeometry.Suspension

universe u
variable {S E Γ : Type u} [TopologicalSpace S] [TopologicalSpace E] [Group Γ]
  [MulAction Γ E] [ContinuousConstSMul Γ E] {p : E → S} (cover : IsCoveringMap p)
  (invariant : ∀ g : Γ, ∀ x : E, p (g • x) = p x)
  (frame : (s : S) → CoverFiber p s)
  (free : ∀ s (g : Γ), g • (frame s).val = (frame s).val → g = 1)
  (transitive : ∀ s (b : CoverFiber p s), ∃ g : Γ, g • (frame s).val = b.val)
  [SimplyConnectedSpace E]

local notation "D" => deckFunctor cover invariant frame free transitive

/-- Inverse deck displacement identifies the fundamental group at the
chosen lift with the deck group, with mathlib's product convention. -/
def deckGroupEquiv (s : S) : FundamentalGroup S s ≃* Γ :=
  MulEquiv.ofBijective (show FundamentalGroup S s →* Γ from {
    toFun h := (D).map h.asHom
    map_one' := (D).map_id (.mk s)
    map_mul' g h := (D).map_comp h.asHom g.asHom }) ⟨by
      intro g h eq
      exact End.ext ((D).map_injective eq), by
      intro k
      obtain ⟨a,ha⟩ := (D).map_surjective (show (D).obj (.mk s) ⟶ (D).obj (.mk s) from k)
      exact ⟨End.of a,ha⟩⟩

local notation "d" => deckGroupEquiv cover invariant frame free transitive

/-- Transfer a prescribed fundamental-group representation to the group
acting on the universal cover for the geometric quotient construction. -/
def givenDeckRepresentation {s : S} (M : Action ComplexManifold.{u} (FundamentalGroup S s)) :
    Action ComplexManifold.{u} Γ where
  V := M.V
  ρ := M.ρ.comp (d s).symm.toMonoidHom

theorem recover_givenRepresentation {s : S}
    (M : Action ComplexManifold.{u} (FundamentalGroup S s)) (loop : FundamentalGroup S s) :
    (representedTransport cover invariant frame free transitive
      (givenDeckRepresentation cover invariant frame free transitive M)).map loop.asHom = (M.ρ loop).asHom := by
  rw [representedTransport_map]
  change (M.ρ ((d s).symm ((d s) loop))).asHom = (M.ρ loop).asHom
  rw [MulEquiv.symm_apply_apply]

end NonlinearHodge.PaperGeometry.Suspension
