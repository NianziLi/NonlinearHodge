import ComplexFiberBundle.Geometry.Mabuchi.AubinMabuchi

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open MongeAmpere Aubin

namespace ComplexFiberBundle.Geometry.Mabuchi.Delta
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω A : Forms n Y} {ρ : ℝ → Forms n Y} {U f : ℝ → Y → ℝ}

/-- Material derivative for the convention ρ = Ω + ddᶜU. -/
def D (ρ : ℝ → Forms n Y) (U f : ℝ → Y → ℝ) (t : ℝ) (y : Y) :=
  timePotential f t y - (1/2:ℝ) * gradientAction (ρ t) (timePotential U t) (f t) y

end ComplexFiberBundle.Geometry.Mabuchi.Delta
end
