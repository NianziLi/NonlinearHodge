import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Spaces
import ComplexFiberBundle.Cohomology.Dolbeault.CoverDolbeault

/-! # Detecting locally bijective presheaf maps on a chart cover -/

open CategoryTheory Opposite TopologicalSpace

namespace NonlinearHodge.PaperGeometry.TensorLocalCriterion

universe u v w
variable {X : Type u} [TopologicalSpace X] {ι : Type w}
  (C : CoverDolbeault.OpenCover X ι) {F G : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v}} (η : F ⟶ G)

/-- If the map is injective on sections of all opens in a chart, equality of
two images implies local equality of their preimages on every open. -/
theorem locallyInjective_of_cover
    (h : ∀ (i : ι) (O : Opens X), O ≤ C.U i → Function.Injective (η.app (op O))) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) η where
  equalizerSieve_mem {O} s t e x hx := by
    obtain ⟨i, hi⟩ := C.covers x
    let V := O.unop ⊓ C.U i
    let r : V ⟶ O.unop := homOfLE inf_le_left
    refine ⟨V, r, ?_, hx, hi⟩
    apply h i V inf_le_right
    exact (NatTrans.naturality_apply η r.op s).trans
      ((congrArg (G.map r.op) e).trans (NatTrans.naturality_apply η r.op t).symm)

/-- If every section of the target on an open in a chart has a preimage,
any section on any open has a preimage on a neighborhood of every point. -/
theorem locallySurjective_of_cover
    (h : ∀ (i : ι) (O : Opens X), O ≤ C.U i → Function.Surjective (η.app (op O))) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) η where
  imageSieve_mem {O} s x hx := by
    obtain ⟨i, hi⟩ := C.covers x
    let V := O ⊓ C.U i
    let r : V ⟶ O := homOfLE inf_le_left
    exact ⟨V, r, h i V inf_le_right (G.map r.op s), hx, hi⟩

/-- Sectionwise isomorphisms on chart subopens give a locally bijective map
even when the source is only a presheaf. -/
theorem locallyBijective_of_cover
    (h : ∀ (i : ι) (O : Opens X), O ≤ C.U i → Function.Bijective (η.app (op O))) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) η ∧
      Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) η :=
  ⟨locallyInjective_of_cover C η (fun i O hi => (h i O hi).1),
   locallySurjective_of_cover C η (fun i O hi => (h i O hi).2)⟩

end NonlinearHodge.PaperGeometry.TensorLocalCriterion
