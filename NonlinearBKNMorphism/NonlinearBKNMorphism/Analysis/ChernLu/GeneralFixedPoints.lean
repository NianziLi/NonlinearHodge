import NonlinearBKNMorphism.Analysis.ChernLu.GeneralSchwarz

/-!
# Fixed points on a compact connected Hermitian base

In Corollary 3.22 closedness belongs to the fiber form. Evaluation and
descent use the based path cover. A section provides a point of the fiber,
and a fixed point does as well, so the equivalence also covers an empty
fiber.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.General.Representation

open Bochner NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff

universe u

local instance realManifoldOfComplex (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

variable {K : PointedBase.{u}} [CompactSpace K.S.carrier] (L : Representation K)
    (Ω : Subfibrations.TwoForm K.S.model K.S.carrier)
    (hΩ : Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) Ω)
    (η : Subfibrations.TwoForm L.Y.model L.Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex L.Y.model L.Y.carrier) η)
    (hp : Preserves L η) (hd : Subfibrations.ClosedTwo η)
    {μ κ : ℝ} (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ μ)
    (hk : 0 ≤ κ) (hc : sectionalBound η hη κ) (hpos : 0 < μ + κ)

/-- The value of a section in the based fiber. -/
def basedValue (u : SectionsOf L) : L.Y.carrier :=
  L.coord (D K) (PathCover.origin K) (u.val.map K.s₀.as)

include hp hd hm hb hk hc hpos in
/-- Every holomorphic section is parallel for the canonical connection. -/
theorem quotient_flat (u : SectionsOf L) :
    letI : Nonempty L.Y.carrier := ⟨basedValue L u⟩
    Sections.IsFlat u.val (L.realConnection (D K) (PathCover.surjective K)) := by
  let : Nonempty L.Y.carrier := ⟨basedValue L u⟩
  exact flat_section (suspension L) (L.realConnection (D K) (PathCover.surjective K))
    (holCharts L) (isParallel L) u Ω hΩ η hη (isometric L hp) hd
    inferInstance hm hb hk hc hpos

private def fixedNonempty [Nonempty L.Y.carrier] (hp : Preserves L η)
    (hd : Subfibrations.ClosedTwo η) (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ μ)
    (hk : 0 ≤ κ) (hc : sectionalBound η hη κ) (hpos : 0 < μ + κ) :
    SectionsOf L ≃ MulAction.fixedPoints K.PiOne L.Y.carrier :=
  sectionEquivFixed (suspension L) (L.realConnection (D K) (PathCover.surjective K))
    (holCharts L) Ω hΩ η hη (isParallel L) (isometric L hp) hd
    inferInstance hm hb hk hc hpos (PathCover.origin K)

/-- Evaluation at the origin is inverse to descent of the constant map.
No nonemptiness hypothesis on the fiber is needed. -/
def quotientFixed (hp : Preserves L η) (hd : Subfibrations.ClosedTwo η)
    (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ μ)
    (hk : 0 ≤ κ) (hc : sectionalBound η hη κ) (hpos : 0 < μ + κ) :
    SectionsOf L ≃ MulAction.fixedPoints K.PiOne L.Y.carrier where
  toFun u :=
    letI : Nonempty L.Y.carrier := ⟨basedValue L u⟩
    fixedNonempty L Ω hΩ η hη hp hd hm hb hk hc hpos u
  invFun y :=
    letI : Nonempty L.Y.carrier := ⟨y.val⟩
    (fixedNonempty L Ω hΩ η hη hp hd hm hb hk hc hpos).symm y
  left_inv u := by
    let : Nonempty L.Y.carrier := ⟨basedValue L u⟩
    exact (fixedNonempty L Ω hΩ η hη hp hd hm hb hk hc hpos).left_inv u
  right_inv y := by
    let : Nonempty L.Y.carrier := ⟨y.val⟩
    exact (fixedNonempty L Ω hΩ η hη hp hd hm hb hk hc hpos).right_inv y

theorem quotientFixed_apply (u : SectionsOf L) :
    (quotientFixed L Ω hΩ η hη hp hd hm hb hk hc hpos u).val =
      L.coord (D K) (PathCover.origin K) (u.val.map K.s₀.as) := rfl

theorem quotientFixed_symm_apply (y : MulAction.fixedPoints K.PiOne L.Y.carrier)
    (p : PathCover K) :
    ((quotientFixed L Ω hΩ η hη hp hd hm hb hk hc hpos).symm y).val.map ((D K).π p) =
      L.point (D K) p y.val :=
  (suspension L).descend_apply ⟨fun _ => y.val,fun γ _ => (y.property γ).symm⟩ p

include hp hd hm hb hk hc hpos in
/-- Every section is the descent of the constant map with the value at
the chosen point. This description includes all lifts of each base point. -/
theorem quotient_section_constant (u : SectionsOf L) (p : PathCover K) :
    u.val.map ((D K).π p) = L.point (D K) p (basedValue L u) := by
  let e := quotientFixed L Ω hΩ η hη hp hd hm hb hk hc hpos
  have he : (e.symm (e u)).val.map ((D K).π p) = L.point (D K) p (e u).val :=
    quotientFixed_symm_apply L Ω hΩ η hη hp hd hm hb hk hc hpos (e u) p
  rw [e.symm_apply_apply] at he
  exact he

include hp hd hm hb hk hc hpos in
theorem quotient_exists :
    Nonempty (SectionsOf L) ↔ ∃ y : L.Y.carrier, ∀ γ : K.PiOne, monodromy L γ y = y := by
  rw [(quotientFixed L Ω hΩ η hη hp hd hm hb hk hc hpos).nonempty_congr]
  exact ⟨fun ⟨y⟩ => ⟨y.val,y.property⟩,fun ⟨y,hy⟩ => ⟨⟨y,hy⟩⟩⟩

end NonlinearBKNMorphism.ChernLu.Normal.General.Representation
