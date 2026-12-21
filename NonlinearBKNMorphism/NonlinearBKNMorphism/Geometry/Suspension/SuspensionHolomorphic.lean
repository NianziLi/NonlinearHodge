import NonlinearBKNMorphism.Geometry.Suspension.SuspensionBundle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! # Holomorphic transitions on the suspension quotient -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Suspension

variable {S E Γ Y : Type*} [Group Γ] [MulAction Γ E] [MulAction Γ Y]
  [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace Y]
  [TopologicalSpace Γ] [DiscreteTopology Γ] [ContinuousConstSMul Γ Y]
  (p : E → S) (preserve : ∀ g : Γ, ∀ e : E, p (g • e) = p e)
  {O J : Opens S} (C : DeckChart p preserve O) (D : DeckChart p preserve J)

omit [DiscreteTopology Γ] [TopologicalSpace Y] [ContinuousConstSMul Γ Y] in
theorem project_fromProduct (s : J) (y : Y) :
    project p preserve (fromProduct p preserve D (s, y)).val = s.val := by
  change p (D.product.symm (s, 1)).val = _
  rw [← D.base]
  exact congrArg (fun a : J × Γ => a.1.val) (D.product.apply_symm_apply _)

/-- Reinterpret a point lifted by the second chart in the domain of the first. -/
def pointOnOverlap (s : ↥(O ⊓ J)) (y : Y) : RestrictedTarget p preserve O Y :=
  ⟨(fromProduct p preserve D (⟨s.val,s.property.2⟩,y)).val, by
    rw [project_fromProduct]; exact s.property.1⟩

/-- The change of product coordinates on the quotient, transported to the
open intersection of the two base charts. -/
def overlapMap (hp : Continuous p) (z : ↥(O ⊓ J) × Y) : ↥(O ⊓ J) × Y :=
  (z.1, (productHomeomorph p preserve C hp O.isOpen (pointOnOverlap p preserve D z.1 z.2)).2)

theorem overlapMap_apply (hp : Continuous p) (s : ↥(O ⊓ J)) (y : Y) :
    overlapMap p preserve C D hp (s,y) =
      (s, (deckTransition p preserve C D s)⁻¹ • y) := by
  refine Prod.ext ?_ ?_
  · rfl
  let a := D.product.symm (⟨s.val,s.property.2⟩,1)
  have ha : p a.val ∈ O := by
    have eq := project_fromProduct p preserve D (⟨s.val,s.property.2⟩ : J) y
    change p a.val = s.val at eq
    exact eq ▸ s.property.1
  let v : RestrictedSource p O Y := ⟨(a.val,y),ha⟩
  change (toProduct p preserve C hp O.isOpen (restrictedQuotient p preserve v)).2 = _
  rw [toProduct_onRep]
  exact congrArg Prod.snd (chartTransition_fiber p preserve C D s y)

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [ChartedSpace B S] [ChartedSpace V Y]

/-- Holomorphicity on the overlap of two quotient charts follows from the
holomorphic action of each deck transformation on the fiber. -/
theorem contMDiff_overlapMap (hp : Continuous p)
    (hol : ∀ g : Γ, ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ⊤ (fun y : Y => g • y)) :
    ContMDiff ((𝓘(ℂ,B)).prod 𝓘(ℂ,V)) ((𝓘(ℂ,B)).prod 𝓘(ℂ,V)) ⊤
      (overlapMap p preserve C D hp (Y := Y)) := by
  intro z
  let g := deckTransition p preserve C D z.1
  have hconst : ∀ᶠ w : ↥(O ⊓ J) × Y in 𝓝 z, deckTransition p preserve C D w.1 = g := by
    exact ((continuous_deckTransition p preserve C D).comp continuous_fst).continuousAt
      (isOpen_discrete ({g} : Set Γ) |>.mem_nhds (Set.mem_singleton g))
  have h : ContMDiff ((𝓘(ℂ,B)).prod 𝓘(ℂ,V)) ((𝓘(ℂ,B)).prod 𝓘(ℂ,V)) ⊤
      (fun w : ↥(O ⊓ J) × Y => (w.1, g⁻¹ • w.2)) :=
    contMDiff_fst.prodMk ((hol g⁻¹).comp contMDiff_snd)
  apply h.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [hconst] with w hw
  exact (overlapMap_apply p preserve C D hp w.1 w.2).trans (by rw [hw])

end NonlinearHodge.PaperGeometry.Suspension
