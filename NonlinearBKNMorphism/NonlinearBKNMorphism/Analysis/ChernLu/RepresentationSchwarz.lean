import NonlinearBKNMorphism.Analysis.ChernLu.RepresentationSuspension
import NonlinearBKNMorphism.Analysis.ChernLu.NormalMilnor

/-!
# Schwarz estimates on the canonical monodromy quotient

The input is an arbitrary isometric monodromy action on a complex
manifold. The covering space, the quotient and the connection all
come from that action.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.Representation

open Bochner NonlinearHodge.PaperGeometry Graphs.Suspension
open NzLean.NonlinearHarmonicMetrics.Definition520
open scoped Manifold Topology ContDiff Canonical

universe u

local instance quotientUnderlying (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

variable {K : KahlerBase.{u}} (L : Representation K) [Nonempty L.Y.carrier]
    (Ω : Subfibrations.TwoForm K.S.model K.S.carrier)
    (hΩ : Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) Ω)
    (η : Subfibrations.TwoForm L.Y.model L.Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex L.Y.model L.Y.carrier) η)
    (hp : Preserves L η)
    {μ κ : ℝ}

abbrev SectionsOf := Schwarz.Suspension.HolomorphicSections K.S.model L.Y.model (L.project (D K))

variable (u : SectionsOf L)

include hp in
theorem quotient_schwarz (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ (-μ))
    (hk : 0 < κ) (hc : bisectionalBound η hη κ) :
    FormBound (suspension L) u Ω hΩ η (κ⁻¹ * μ) ∧
      (μ = 0 → Sections.IsFlat u.val (L.realConnection (D K) (PathCover.surjective K))) :=
  schwarz_section (suspension L) (L.realConnection (D K) (PathCover.surjective K)) (holCharts L) (isParallel L) u Ω hΩ η hη
    (isometric L hp) (.inl K.compact) hm hb hk hc

variable (hd : Subfibrations.ClosedTwo η)

include hp hd in
theorem quotient_royden (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ (-μ))
    (hk : 0 < κ) (hc : sectionalBound η hη κ)
    (hr : 0 < verticalRank (suspension L) (L.realConnection (D K) (PathCover.surjective K)) (holCharts L) (isParallel L) u) :
    let d := verticalRank (suspension L) (L.realConnection (D K) (PathCover.surjective K)) (holCharts L) (isParallel L) u
    FormBound (suspension L) u Ω hΩ η (μ * d / (κ * (d + 1))) :=
  royden_section (suspension L) (L.realConnection (D K) (PathCover.surjective K)) (holCharts L) (isParallel L) u Ω hΩ η hη
    (isometric L hp) hd (.inl K.compact) hm hb hk hc hr

section Integrated

open MeasureTheory

variable [MeasurableSpace K.S.model] [BorelSpace K.S.model]
    [MeasurableSpace K.S.carrier] [BorelSpace K.S.carrier]

local instance : CompactSpace K.S.carrier := K.compact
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

include hp hd in
theorem quotient_milnor_wood {genus : ℕ} (hn : Module.finrank ℂ K.S.model = 1)
    (hvol : (wedgeVolume Ω hΩ).real Set.univ = 4 * Real.pi * (genus - 1))
    (hb : cotangentBound Ω hΩ (-1)) (hk : 0 < κ) (hc : sectionalBound η hη κ) :
    0 ≤ sectionalToledo (suspension L) u Ω hΩ η ∧
      sectionalToledo (suspension L) u Ω hΩ η ≤ (genus - 1) / κ :=
  sectional_milnor_wood (suspension L) (L.realConnection (D K) (PathCover.surjective K))
    (holCharts L) (isParallel L) u Ω hΩ η hη (isometric L hp) hd hn hvol hb hk hc

end Integrated

variable (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ μ)
    (hk : 0 ≤ κ) (hc : sectionalBound η hη κ) (hpos : 0 < μ + κ)

include hp hd hm hb hk hc hpos in
theorem quotient_flat : Sections.IsFlat u.val (L.realConnection (D K) (PathCover.surjective K)) :=
  flat_section (suspension L) (L.realConnection (D K) (PathCover.surjective K)) (holCharts L) (isParallel L) u Ω hΩ η hη
    (isometric L hp) hd K.compact hm hb hk hc hpos

def quotientFixed (hp : Preserves L η) (hd : Subfibrations.ClosedTwo η)
    (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ μ)
    (hk : 0 ≤ κ) (hc : sectionalBound η hη κ) (hpos : 0 < μ + κ) :
    SectionsOf L ≃ MulAction.fixedPoints K.PiOne L.Y.carrier :=
  sectionEquivFixed (suspension L) (L.realConnection (D K) (PathCover.surjective K)) (holCharts L) Ω hΩ η hη
    (isParallel L) (isometric L hp) hd K.compact hm hb hk hc hpos (PathCover.origin K)

theorem quotientFixed_apply :
    (quotientFixed L Ω hΩ η hη hp hd hm hb hk hc hpos u).val =
      L.coord (D K) (PathCover.origin K) (u.val.map K.s₀.as) := rfl

theorem quotientFixed_symm_apply (y : MulAction.fixedPoints K.PiOne L.Y.carrier)
    (p : PathCover K) :
    ((quotientFixed L Ω hΩ η hη hp hd hm hb hk hc hpos).symm y).val.map ((D K).π p) =
      L.point (D K) p y.val :=
  (suspension L).descend_apply ⟨fun _ => y.val,fun γ _ => (y.property γ).symm⟩ p

include hp hd hm hb hk hc hpos in
theorem quotient_exists_nonempty :
    Nonempty (SectionsOf L) ↔ ∃ y : L.Y.carrier, ∀ γ : K.PiOne, monodromy L γ y = y := by
  rw [(quotientFixed L Ω hΩ η hη hp hd hm hb hk hc hpos).nonempty_congr]
  exact ⟨fun ⟨y⟩ => ⟨y.val,y.property⟩,fun ⟨y,h⟩ => ⟨⟨y,h⟩⟩⟩

omit [Nonempty L.Y.carrier] in
include hp hd hm hb hk hc hpos in
theorem quotient_exists :
    Nonempty (SectionsOf L) ↔ ∃ y : L.Y.carrier, ∀ γ : K.PiOne, monodromy L γ y = y := by
  constructor
  · rintro ⟨s⟩
    let _ : Nonempty L.Y.carrier := ⟨L.coord (D K) (PathCover.origin K) (s.val.map K.s₀.as)⟩
    exact (quotient_exists_nonempty L Ω hΩ η hη hp hd hm hb hk hc hpos).mp ⟨s⟩
  · rintro ⟨y,hy⟩
    let _ : Nonempty L.Y.carrier := ⟨y⟩
    exact (quotient_exists_nonempty L Ω hΩ η hη hp hd hm hb hk hc hpos).mpr ⟨y,hy⟩

end NonlinearBKNMorphism.ChernLu.Normal.Representation

