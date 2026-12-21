import NonlinearBKNMorphism.Geometry.Suspension.SuspensionHolomorphic

/-! # The complex manifold atlas of a suspension -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Suspension

variable {S E Γ Y : Type*} [Group Γ] [MulAction Γ E] [MulAction Γ Y]
  [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace Y]
  [TopologicalSpace Γ] [DiscreteTopology Γ] [ContinuousConstSMul Γ Y] [Nonempty Y]
  (p : E → S) (preserve : ∀ g : Γ, ∀ e : E, p (g • e) = p e)
  {O J : Opens S} (C : DeckChart p preserve O) (D : DeckChart p preserve J)
  (hp : Continuous p)

local notation "T" => Total Γ E Y
local notation "triv" => trivialization (Y := Y) p preserve

theorem trivialization_apply_product (s₀ : O) (x : RestrictedTarget p preserve O Y) :
    triv C hp O.isOpen s₀ x.val =
      ((toProduct p preserve C hp O.isOpen x).1.val,
       (toProduct p preserve C hp O.isOpen x).2) := by
  let U : Opens T := ⟨project p preserve ⁻¹' O,
    O.isOpen.preimage (continuous_project (Y := Y) p preserve hp)⟩
  let e := U.openPartialHomeomorphSubtypeCoe (show Nonempty U from ⟨x⟩)
  have h : e.symm x.val = x := e.left_inv (Set.mem_univ _)
  change ((toProduct p preserve C hp O.isOpen (e.symm x.val)).1.val,
    (toProduct p preserve C hp O.isOpen (e.symm x.val)).2) = _
  rw [h]

theorem trivialization_symm_product (s₀ s : O) (y : Y) :
    (triv C hp O.isOpen s₀).toOpenPartialHomeomorph.symm (s.val,y) =
      (fromProduct p preserve C (s,y)).val := by
  let x := fromProduct p preserve C (s,y)
  have h := trivialization_apply_product p preserve C hp s₀ x
  have eq : toProduct p preserve C hp O.isOpen x = (s,y) :=
    (productHomeomorph (Y := Y) p preserve C hp O.isOpen).apply_symm_apply (s,y)
  rw [eq] at h
  rw [← h]
  apply (triv C hp O.isOpen s₀).toOpenPartialHomeomorph.left_inv
  apply (triv C hp O.isOpen s₀).mem_source.mpr
  change project p preserve x.val ∈ O
  rw [project_fromProduct]
  exact s.property

theorem changeChart_apply (s₀ : O) (t₀ : J) (s : ↥(O ⊓ J)) (y : Y) :
    ((triv D hp J.isOpen t₀).toOpenPartialHomeomorph.symm.trans
      (triv C hp O.isOpen s₀).toOpenPartialHomeomorph) (s.val,y) =
      (s.val,(deckTransition p preserve C D s)⁻¹ • y) := by
  change (triv C hp O.isOpen s₀) ((triv D hp J.isOpen t₀).toOpenPartialHomeomorph.symm _) = _
  rw [trivialization_symm_product p preserve D hp t₀ ⟨s.val,s.property.2⟩]
  let q := pointOnOverlap p preserve D s y
  change (triv C hp O.isOpen s₀) q.val = _
  rw [trivialization_apply_product]
  apply Prod.ext
  · exact (toProduct_base p preserve C hp O.isOpen q).trans
      (project_fromProduct p preserve D ⟨s.val,s.property.2⟩ y)
  · exact congrArg (fun q : ↥(O ⊓ J) × Y => q.2) (overlapMap_apply p preserve C D hp s y)

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [ChartedSpace B S] [ChartedSpace V Y]
local notation "I" => ModelWithCorners.prod 𝓘(ℂ,B) 𝓘(ℂ,V)

theorem contMDiffOn_changeChart (s₀ : O) (t₀ : J)
    (hol : ∀ g : Γ, ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ⊤ (fun y : Y => g • y)) :
    let e := (triv D hp J.isOpen t₀).toOpenPartialHomeomorph.symm.trans
      (triv C hp O.isOpen s₀).toOpenPartialHomeomorph
    ContMDiffOn I I ⊤ e e.source := by
  intro e z hz
  have hs : z.1 ∈ (O ⊓ J : Opens S) := by
    have eq : e.source = ((J : Set S) ∩ O) ×ˢ Set.univ :=
      (triv D hp J.isOpen t₀).symm_trans_source_eq (triv C hp O.isOpen s₀)
    rw [eq] at hz
    exact ⟨hz.1.2,hz.1.1⟩
  let z' : ↥(O ⊓ J) := ⟨z.1,hs⟩
  let g := deckTransition p preserve C D z'
  let A : Set ↥(O ⊓ J) := (deckTransition p preserve C D) ⁻¹' {g}
  have hA : IsOpen A := (isOpen_discrete _).preimage (continuous_deckTransition p preserve C D)
  have hB := (O ⊓ J).isOpen.isOpenEmbedding_subtypeVal.isOpenMap A hA
  have near : ∀ᶠ w : S × Y in 𝓝 z, w.1 ∈ Subtype.val '' A :=
    continuous_fst.continuousAt (hB.mem_nhds ⟨z', rfl,rfl⟩)
  have sm : ContMDiff I I ⊤ (fun w : S × Y => (w.1,g⁻¹ • w.2)) :=
    contMDiff_fst.prodMk ((hol g⁻¹).comp contMDiff_snd)
  apply ContMDiffAt.contMDiffWithinAt
  apply sm.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [near] with w hw
  obtain ⟨s, hs', hsval⟩ := hw
  obtain ⟨x,y⟩ := w
  change s.val = x at hsval
  subst x
  exact (changeChart_apply p preserve C D hp s₀ t₀ s y).trans (by
    change deckTransition p preserve C D s = g at hs'
    rw [hs'])

end NonlinearHodge.PaperGeometry.Suspension
