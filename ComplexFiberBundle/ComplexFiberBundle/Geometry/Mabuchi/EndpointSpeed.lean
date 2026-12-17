import ComplexFiberBundle.Geometry.Mabuchi.RoofImprovement
import ComplexFiberBundle.Geometry.Mabuchi.RoofLocalRegularity
import ComplexFiberBundle.Geometry.Mabuchi.RoofRealizedLimits
import ComplexFiberBundle.Geometry.Mabuchi.RoofEnergyMass

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}


open MeasureTheory Metric Orbit IntegralTransport
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative

variable [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {w : Y → ℝ} {A B : Forms n Y}

/-- For one smooth common strict minorant and one ball, local replacement
followed by mollification yields another global smooth strict minorant.
The weighted mass on the ball is bounded by the global contact masses. -/
theorem local_improvement (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (hA : Kahler A) (hB : Kahler B)
    (ha : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      A c z a b = Ω c z a b + ddc u c z a b)
    (hb : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      B c z a b = Ω c z a b + ddc v c z a b)
    (hw : Endpoint Ω w) (hgap : ∀ y, w y < min (u y) (v y))
    (c : Patch n Y) (x : Coord n) {r : ℝ} (hr : 0 < r)
    (hdom : closedBall x (4*r) ⊆ c.dom)
    (χ : Y → ℝ) (hχ : SmoothPotential (n := n) χ)
    (hn : ∀ y, 0 ≤ χ y) (hs : tsupport χ ⊆ c.param '' ball x r)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (F : Y → ℝ) (C : Forms n Y), Endpoint Ω F ∧
      (∀ y, w y ≤ F y ∧ F y < min (u y) (v y)) ∧ Kahler C ∧
      (∀ (d : Patch n Y) z, z ∈ d.dom → ∀ a b,
        C d z a b = Ω d z a b + ddc F d z a b) ∧
      (∫ y, χ y ∂volumeOf C) ≤
        (∫ y in {y | rooftop Ω u v y = u y}, χ y ∂volumeOf A) +
        (∫ y in {y | rooftop Ω u v y = v y}, χ y ∂volumeOf B) + δ := by
  obtain ⟨H,d,hd,hf,hH,hU,ho,hi,hupp⟩ := roof_local_data hu hv hw hgap c x hr hdom
  have h₄ : ball x (4*r) ⊆ c.dom := ball_subset_closedBall.trans hdom
  have reg := LocalRoof.envelope_regular hr ((hu.base.1 c).1.mono h₄) hf hupp
  obtain ⟨law,hle,p,M,hp,hM,ht,hg⟩ :=
    realized_limits hu hv hw hgap c x hr hdom hd hf hH hU ho hi reg
  exact improve_with_realizations hu hv hA hB ha hb c x hr hdom χ hχ hn hs δ hδ hf hH
    law hle p hp hM ht hg

/-- The two contact measures of the supremum of smooth common minorants
have combined mass at least the Kähler volume. -/
theorem rooftop_contact_mass (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (hA : Kahler A) (hB : Kahler B)
    (ha : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      A c z a b = Ω c z a b + ddc u c z a b)
    (hb : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      B c z a b = Ω c z a b + ddc v c z a b) :
    (volumeOf A).real univ ≤
      (volumeOf A).real {y | rooftop Ω u v y = u y} +
      (volumeOf B).real {y | rooftop Ω u v y = v y} := by
  apply contact_mass_of_improvements hu hv hA hB ha
  intro w hw hg c x r hr hd χ hχ hn hs δ hδ
  exact local_improvement hu hv hA hB ha hb hw hg c x hr hd χ hχ hn hs δ hδ

/-- For the envelope of smooth strip competitors the final integrated
speed is at most the initial integrated speed in their endpoint volumes. -/
theorem endpoint_speed (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (hA : Kahler A) (hB : Kahler B)
    (ha : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      A c z a b = Ω c z a b + ddc u c z a b)
    (hb : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      B c z a b = Ω c z a b + ddc v c z a b) :
    (∫ y, finishSpeed Ω u v y ∂volumeOf B) ≤ ∫ y, startSpeed Ω u v y ∂volumeOf A := by
  apply shifted_roof_speed hu hv hA hB ha hb
  intro _ _ _ hv' hb'
  exact rooftop_contact_mass hu hv' hA hB ha hb'

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end