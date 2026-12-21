import NonlinearBKNMorphism.Analysis.Schwarz.CompleteKahler
import NonlinearBKNMorphism.Analysis.ChernLu.GeneralSchwarz
import NonlinearBKNMorphism.Analysis.ChernLu.GraphSchwarz
import NonlinearBKNMorphism.Geometry.Subfibrations.CompleteKahler

/-!
# Schwarz estimates on complete Kähler bases

The base is endowed with its intrinsic complete metric. The conclusions
for monodromy quotients and graphs use no maximum principle hypothesis.
-/

noncomputable section

open NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism

open Bochner ChernLu.Normal

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000

universe u

section Maximum

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S] [T2Space S] [ConnectedSpace S]

/-- The complete Kähler condition in the intrinsic formulation of
Lemma 5.3 gives the maximum principle used in Theorems 3.19 and 3.21. -/
theorem Schwarz.maximum_of_complete_kahler (Ω : Subfibrations.TwoForm B S)
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (h : Subfibrations.IsCompleteKahler Ω) {μ : ℝ} (hb : cotangentBound Ω hΩ μ) :
    Schwarz.OmoriYau (unitaryFrame Ω hΩ) := by
  let _ : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  let _ := ChartedSpace.locallyCompactSpace B S
  let _ := Subfibrations.complexAtlasSmooth B S
  let _ := Subfibrations.realAtlasOfComplex B S
  obtain ⟨hd,_,hc⟩ := h
  exact Schwarz.omoriYau_of_complete_kahler Ω hΩ hc hd hb

end Maximum

namespace ChernLu.Normal.General.Representation

open NzLean.NonlinearHarmonicMetrics.Definition520

local instance completeUnderlying (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

variable {K : PointedBase.{u}} (L : Representation K)
    (Ω : Subfibrations.TwoForm K.S.model K.S.carrier)
    (hΩ : Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) Ω)
    (η : Subfibrations.TwoForm L.Y.model L.Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex L.Y.model L.Y.carrier) η)
    (hp : Preserves L η) (u : SectionsOf L)
    (h : Subfibrations.IsCompleteKahler Ω)
    {μ κ : ℝ}

include u in
/-- A section over the basepoint supplies the element needed to define
the horizontal connection. -/
theorem fiber_of_section : Nonempty L.Y.carrier :=
  ⟨L.value (D K) (u.val.map K.s₀.as)⟩

include hp h in
/-- Theorem 1.3 for the quotient of an arbitrary representation by
holomorphic isometries on the fiber. -/
theorem complete_quotient_schwarz (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ (-μ))
    (hk : 0 < κ) (hc : bisectionalBound η hη κ) :
    letI := fiber_of_section L u
    FormBound (suspension L) u Ω hΩ η (κ⁻¹ * μ) ∧
      (μ = 0 → Sections.IsFlat u.val (L.realConnection (D K) (PathCover.surjective K))) := by
  let _ := K.connected
  let _ := fiber_of_section L u
  exact quotient_schwarz L Ω hΩ η hη hp u
    (.inr (Schwarz.maximum_of_complete_kahler Ω hΩ h hb)) hm hb hk hc

include hp h in
/-- Theorem 3.21 on a complete Kähler base, in positive vertical rank. -/
theorem complete_quotient_royden (hd : Subfibrations.ClosedTwo η)
    (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ (-μ))
    (hk : 0 < κ) (hc : sectionalBound η hη κ)
    (hr : letI := fiber_of_section L u
          0 < verticalRank (suspension L) (L.realConnection (D K) (PathCover.surjective K))
            (holCharts L) (isParallel L) u) :
    letI := fiber_of_section L u
    let d := verticalRank (suspension L) (L.realConnection (D K) (PathCover.surjective K))
      (holCharts L) (isParallel L) u
    FormBound (suspension L) u Ω hΩ η (μ * d / (κ * (d + 1))) := by
  let _ := K.connected
  let _ := fiber_of_section L u
  exact quotient_royden L Ω hΩ η hη hp u
    (.inr (Schwarz.maximum_of_complete_kahler Ω hΩ h hb)) hd hm hb hk hc hr

end ChernLu.Normal.General.Representation

namespace ChernLu.Normal.GraphMap

variable {M N : ComplexManifold.{u}} [ConnectedSpace M.carrier]
    (φ : ComplexManifold.HolomorphicMap M N)
    (η : Subfibrations.TwoForm N.model N.carrier)
    (Ω : Subfibrations.TwoForm M.model M.carrier)
    (hΩ : Subfibrations.Hermitian (baseComplex M.model M.carrier) Ω)
    (hη : Subfibrations.Hermitian (baseComplex N.model N.carrier) η)
    (h : Subfibrations.IsCompleteKahler Ω)

include h hη in
/-- The two classical curvature regimes in Remark 3.20. -/
theorem complete_yau {K₁ K₂ : ℝ} (hb : cotangentBound Ω hΩ K₁)
    (hk : K₂ < 0) (hc : bisectionalBound η hη (-K₂)) :
    (0 ≤ K₁ → ∀ s t, φ s = φ t) ∧
    (K₁ < 0 → Bound φ η Ω hΩ (K₁ / K₂)) :=
  yau φ η Ω hΩ hη (.inr (Schwarz.maximum_of_complete_kahler Ω hΩ h hb)) hb hk hc

include h hη in
/-- The sectional curvature bound for an ordinary holomorphic map.
The rank is the maximum rank of its differential. -/
theorem complete_royden (hd : Subfibrations.ClosedTwo η)
    {μ κ : ℝ} (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ (-μ))
    (hk : 0 < κ) (hc : sectionalBound η hη κ) (hr : 0 < rank φ) :
    Bound φ η Ω hΩ (μ * rank φ / (κ * (rank φ + 1))) :=
  royden φ η Ω hΩ hη hd (.inr (Schwarz.maximum_of_complete_kahler Ω hΩ h hb))
    hm hb hk hc hr

end ChernLu.Normal.GraphMap

end NonlinearBKNMorphism

