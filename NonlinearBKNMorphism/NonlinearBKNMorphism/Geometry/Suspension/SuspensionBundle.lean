import NonlinearBKNMorphism.Geometry.Coverings.DeckChart
import NonlinearBKNMorphism.Geometry.Suspension.SuspensionPath

/-! # Local trivializations of a suspension over a regular covering -/

noncomputable section
open Set Topology TopologicalSpace

namespace NonlinearHodge.PaperGeometry.Suspension

variable {S E Γ Y : Type*} [Group Γ] [MulAction Γ E] [MulAction Γ Y]
  [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace Y]
  [TopologicalSpace Γ] [DiscreteTopology Γ] [ContinuousConstSMul Γ Y]

variable (p : E → S) (invariant : ∀ g : Γ, ∀ a : E, p (g • a) = p a)
  {O : Set S} (C : DeckChart p invariant O) (hp : Continuous p) (hO : IsOpen O)

local notation "T" => (Total Γ E Y)

variable [Nonempty Y] (s₀ : O)

/-- A deck chart gives an actual topological fiber bundle trivialization
of the suspension. -/
def trivialization : Bundle.Trivialization Y (project (Y := Y) p invariant) := by
  classical
  let P : T → S := project p invariant
  let Src : Opens T := ⟨P ⁻¹' O, hO.preimage (continuous_project (Y := Y) p invariant hp)⟩
  let Dst : Opens (S × Y) := ⟨O ×ˢ Set.univ, hO.prod isOpen_univ⟩
  let H : Src ≃ₜ O × Y := productHomeomorph (Y := Y) p invariant C hp hO
  let H' : Dst ≃ₜ O × Y :=
    (Homeomorph.Set.prod O (Set.univ : Set Y)).trans
      ((Homeomorph.refl O).prodCongr (Homeomorph.Set.univ Y))
  let K : Src ≃ₜ Dst := H.trans H'.symm
  let d₀ : Dst := ⟨(s₀.val, Classical.choice ‹Nonempty Y›), s₀.property, Set.mem_univ _⟩
  have hSrc : Nonempty Src := ⟨K.symm d₀⟩
  have hDst : Nonempty Dst := ⟨d₀⟩
  let u := Src.openPartialHomeomorphSubtypeCoe hSrc
  let v := Dst.openPartialHomeomorphSubtypeCoe hDst
  let M := (u.symm.trans K.toOpenPartialHomeomorph).trans v
  have huS : u.source = Set.univ := Src.openPartialHomeomorphSubtypeCoe_source hSrc
  have huT : u.target = Src := Src.openPartialHomeomorphSubtypeCoe_target hSrc
  have hvS : v.source = Set.univ := Dst.openPartialHomeomorphSubtypeCoe_source hDst
  have hvT : v.target = Dst := Dst.openPartialHomeomorphSubtypeCoe_target hDst
  have hMs : M.source = Src := by simp [M, huT, hvS]
  have hMt : M.target = Dst := by simp [M, huS, hvT]
  refine ⟨M, O, hO, hMs, hMt, ?_⟩
  intro z hz
  have hx : z ∈ (Src : Set T) := hMs ▸ hz
  have he : u.symm z = ⟨z, hx⟩ := by
    apply Subtype.ext
    exact u.right_inv (huT.symm ▸ hx)
  change (K (u.symm z)).val.1 = P z
  rw [he]
  exact toProduct_base p invariant C hp hO ⟨z, hx⟩

/-- Every base point of a surjective regular covering has a suspension
trivialization, using the actual covering-trivialization API. -/
theorem exists_trivialization_of_regularCovering [ContinuousConstSMul Γ E]
    (cover : IsCoveringMap p) (onto : Function.Surjective p)
    (free : ∀ (a : E) (g h : Γ), g • a = h • a → g = h)
    (transitive : ∀ a b : E, p a = p b → ∃ g : Γ, g • a = b) (s : S) :
    ∃ e : Bundle.Trivialization Y (project (Y := Y) p invariant), s ∈ e.baseSet := by
  obtain ⟨O, hs, hO, ⟨C⟩⟩ := exists_deckChart_of_covering p invariant cover onto free transitive s
  exact ⟨trivialization p invariant C cover.continuous hO ⟨s,hs⟩, hs⟩

end NonlinearHodge.PaperGeometry.Suspension
