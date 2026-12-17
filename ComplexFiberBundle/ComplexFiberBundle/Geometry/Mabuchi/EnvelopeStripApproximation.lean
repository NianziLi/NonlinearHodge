import ComplexFiberBundle.Geometry.Mabuchi.StripPotentialPath
import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeLocalApproximation

noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] {Ω : Forms n Y} {u v : Y → ℝ}

/-- The actual envelope of two smooth Kähler potentials admits smooth
approximants with strictly positive mixed Levi forms on the closed strip. -/
theorem envelope_strip_approximation (hu : Endpoint Ω u) (hv : Endpoint Ω v) :
    ∃ W : ℕ → ℝ → Y → ℝ, (∀ j (c : Patch n Y) (p : StripPoint n), p.2 ∈ c.dom →
      ContDiffAt ℝ ∞ (localPath c (W j)) p) ∧ StripApproximation Ω (envelope Ω u v) W :=
  strict_strip_of_local hu.base (fun c x _ hr hd => envelope_local_approximation hu hv c x hr hd)

/-- The approximations can be chosen to be Kähler potential paths for all
real times. The closed-strip estimates include the endpoint spatial Hessians. -/
theorem envelope_potential_path (hu : Endpoint Ω u) (hv : Endpoint Ω v) :
    ∃ (V : ℕ → ℝ → Y → ℝ) (ρ : ℕ → ℝ → Forms n Y),
      (∀ j, BB.PotentialPath Ω (ρ j) (V j)) ∧ StripApproximation Ω (envelope Ω u v) V := by
  obtain ⟨W,hs,h⟩ := envelope_strip_approximation hu hv
  exact h.potential_path hu.base hs

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
