import NonlinearBKNMorphism.Analysis.ChernLu.GeneralSuspension
import NonlinearBKNMorphism.Analysis.ChernLu.RepresentationSchwarz

/-!
# Schwarz estimates on the canonical monodromy quotient

An arbitrary connected pointed complex manifold suffices. The geometric
maximum principle enters only in the estimates, and compactness alone is
used for the integrated conclusion.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.General.Representation

open Bochner NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open scoped Manifold Topology ContDiff

universe u

local instance quotientUnderlying (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

variable {K : PointedBase.{u}} (L : Representation K) [Nonempty L.Y.carrier]
    (Ω : Subfibrations.TwoForm K.S.model K.S.carrier)
    (hΩ : Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) Ω)
    (η : Subfibrations.TwoForm L.Y.model L.Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex L.Y.model L.Y.carrier) η)
    (hp : Preserves L η)
    {μ κ : ℝ}

abbrev SectionsOf := Schwarz.Suspension.HolomorphicSections K.S.model L.Y.model (L.project (D K))

variable (u : SectionsOf L)
    (hM : CompactSpace K.S.carrier ∨ Schwarz.OmoriYau (unitaryFrame Ω hΩ))

include hp hM in
/-- The pointwise estimates and flatness assertion of Theorem 3.19. -/
theorem quotient_schwarz (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ (-μ))
    (hk : 0 < κ) (hc : bisectionalBound η hη κ) :
    FormBound (suspension L) u Ω hΩ η (κ⁻¹ * μ) ∧
      (μ = 0 → Sections.IsFlat u.val (L.realConnection (D K) (PathCover.surjective K))) :=
  schwarz_section (suspension L) (L.realConnection (D K) (PathCover.surjective K)) (holCharts L) (isParallel L) u Ω hΩ η hη
    (isometric L hp) hM hm hb hk hc

variable (hd : Subfibrations.ClosedTwo η)

include hp hΩ hη in
/-- The zero-rank alternative in Theorem 3.21. -/
theorem quotient_rank_zero :
    verticalRank (suspension L) (L.realConnection (D K) (PathCover.surjective K))
      (holCharts L) (isParallel L) u = 0 ↔
    Sections.IsFlat u.val (L.realConnection (D K) (PathCover.surjective K)) :=
  rank_zero (suspension L) (L.realConnection (D K) (PathCover.surjective K))
    (holCharts L) (isParallel L) u Ω hΩ η hη (isometric L hp)

include hp hd hM in
/-- The positive-rank estimates of Theorem 3.21. -/
theorem quotient_royden (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ (-μ))
    (hk : 0 < κ) (hc : sectionalBound η hη κ)
    (hr : 0 < verticalRank (suspension L) (L.realConnection (D K) (PathCover.surjective K)) (holCharts L) (isParallel L) u) :
    let d := verticalRank (suspension L) (L.realConnection (D K) (PathCover.surjective K)) (holCharts L) (isParallel L) u
    FormBound (suspension L) u Ω hΩ η (μ * d / (κ * (d + 1))) :=
  royden_section (suspension L) (L.realConnection (D K) (PathCover.surjective K)) (holCharts L) (isParallel L) u Ω hΩ η hη
    (isometric L hp) hd hM hm hb hk hc hr

section Integrated

open MeasureTheory

variable [MeasurableSpace K.S.model] [BorelSpace K.S.model]
    [MeasurableSpace K.S.carrier] [BorelSpace K.S.carrier]

variable [CompactSpace K.S.carrier]
local instance : FiniteDimensional ℝ K.S.model := Module.Finite.trans (R := ℝ) ℂ K.S.model

include hp hd in
theorem quotient_royden_integrated (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ (-μ))
    (hk : 0 < κ) (hc : sectionalBound η hη κ)
    (hr : 0 < verticalRank (suspension L) (L.realConnection (D K) (PathCover.surjective K))
      (holCharts L) (isParallel L) u) :
    let d := verticalRank (suspension L) (L.realConnection (D K) (PathCover.surjective K))
      (holCharts L) (isParallel L) u
    let n := Module.finrank ℂ K.S.model
    let ν := wedgeVolume Ω hΩ
    (∫ s, sectionEnergy (suspension L) u Ω hΩ η s ∂ν) ≤ μ * d / (κ * (d + 1)) * ν.real Set.univ ∧
    0 ≤ wedgeDegree Ω hΩ (sectionTwo (suspension L) u η) ∧
    wedgeDegree Ω hΩ (sectionTwo (suspension L) u η) ≤ μ * d / (κ * n * (d + 1)) * ν.real Set.univ :=
  royden_integrated (suspension L) (L.realConnection (D K) (PathCover.surjective K))
    (holCharts L) (isParallel L) u Ω hΩ η hη (isometric L hp) hd hm hb hk hc hr

end Integrated

/-- A representation on a compact Kähler base gives the same monodromy
in the less restrictive class of pointed connected bases. -/
def ofCompact {K : KahlerBase.{u}} (L : Normal.Representation K) :
    General.Representation (ofKahlerBase K) := ⟨L.Y,L.ρ⟩

theorem ofCompact_preserves {K : KahlerBase.{u}} (L : Normal.Representation K)
    (η : Subfibrations.TwoForm L.Y.model L.Y.carrier) :
    Preserves (ofCompact L) η ↔ Normal.Representation.Preserves L η := Iff.rfl

end NonlinearBKNMorphism.ChernLu.Normal.General.Representation
