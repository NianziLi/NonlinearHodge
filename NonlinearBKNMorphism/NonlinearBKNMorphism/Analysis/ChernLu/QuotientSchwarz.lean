import NonlinearBKNMorphism.Analysis.ChernLu.PathSuspension
import NonlinearBKNMorphism.Analysis.ChernLu.NormalSchwarz

/-!
# Schwarz estimates on the canonical monodromy quotient

For the monodromy representation of an object of Section 5, all
coverings, charts and connections come from the path-class construction.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.Canonical

open Bochner NonlinearHodge.PaperGeometry Graphs.Suspension
open NzLean.NonlinearHarmonicMetrics.Definition520
open scoped Manifold Topology ContDiff

universe u

local instance realManifold (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K) [Nonempty L.Y.carrier]
    (Ω : Subfibrations.TwoForm K.S.model K.S.carrier)
    (hΩ : Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) Ω)
    (η : Subfibrations.TwoForm L.Y.model L.Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex L.Y.model L.Y.carrier) η)
    (hp : Preserves L η)
    {μ κ : ℝ}

abbrev SectionsOf := Schwarz.Suspension.HolomorphicSections K.S.model L.Y.model ((D K).project L)

variable (u : SectionsOf L)

include hp in
theorem quotient_schwarz (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ (-μ))
    (hk : 0 < κ) (hc : bisectionalBound η hη κ) :
    FormBound (suspension L) u Ω hΩ η (κ⁻¹ * μ) ∧
      (μ = 0 → Sections.IsFlat u.val (PathCover.realConnection L)) :=
  schwarz_section (suspension L) (PathCover.realConnection L) (charts L) (parallel L) u Ω hΩ η hη
    (isometric L hp) (.inl K.compact) hm hb hk hc

variable (hd : Subfibrations.ClosedTwo η)

include hp hd in
theorem quotient_royden (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ (-μ))
    (hk : 0 < κ) (hc : sectionalBound η hη κ)
    (hr : 0 < verticalRank (suspension L) (PathCover.realConnection L) (charts L) (parallel L) u) :
    let d := verticalRank (suspension L) (PathCover.realConnection L) (charts L) (parallel L) u
    FormBound (suspension L) u Ω hΩ η (μ * d / (κ * (d + 1))) :=
  royden_section (suspension L) (PathCover.realConnection L) (charts L) (parallel L) u Ω hΩ η hη
    (isometric L hp) hd (.inl K.compact) hm hb hk hc hr

variable (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ μ)
    (hk : 0 ≤ κ) (hc : sectionalBound η hη κ) (hpos : 0 < μ + κ)

include hp hd hm hb hk hc hpos in
theorem quotient_flat : Sections.IsFlat u.val (PathCover.realConnection L) :=
  flat_section (suspension L) (PathCover.realConnection L) (charts L) (parallel L) u Ω hΩ η hη
    (isometric L hp) hd K.compact hm hb hk hc hpos

def quotientFixed (hp : Preserves L η) (hd : Subfibrations.ClosedTwo η)
    (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ μ)
    (hk : 0 ≤ κ) (hc : sectionalBound η hη κ) (hpos : 0 < μ + κ) :
    SectionsOf L ≃ MulAction.fixedPoints K.PiOne L.Y.carrier :=
  sectionEquivFixed (suspension L) (PathCover.realConnection L) (charts L) Ω hΩ η hη
    (parallel L) (isometric L hp) hd K.compact hm hb hk hc hpos (PathCover.origin K)

theorem quotientFixed_apply :
    (quotientFixed L Ω hΩ η hη hp hd hm hb hk hc hpos u).val =
      (D K).coord L (PathCover.origin K) (u.val.map K.s₀.as) := rfl

include hp hd hm hb hk hc hpos in
theorem quotient_exists :
    Nonempty (SectionsOf L) ↔ ∃ y : L.Y.carrier, ∀ γ : K.PiOne, CoverAtlas.monodromy L γ y = y := by
  rw [(quotientFixed L Ω hΩ η hη hp hd hm hb hk hc hpos).nonempty_congr]
  exact ⟨fun ⟨y⟩ => ⟨y.val,y.property⟩,fun ⟨y,h⟩ => ⟨⟨y,h⟩⟩⟩

end NonlinearBKNMorphism.ChernLu.Normal.Canonical

