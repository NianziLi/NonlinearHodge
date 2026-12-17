import ComplexFiberBundle.Geometry.Mabuchi.DeltaLaplacian
import ComplexFiberBundle.Geometry.Mabuchi.DeltaTransfer

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open IntegralTransport PotentialConnection Orbit Delta

namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω A : Forms n Y} {ρ : ℝ → Forms n Y} {U f h b : ℝ → Y → ℝ}

/-- The linearized operator for the space-time Monge–Ampère equation,
in real gradient coordinates for the path Ω + ddᶜU. -/
def L (ρ : ℝ → Forms n Y) (U f : ℝ → Y → ℝ) (t : ℝ) (y : Y) :=
  D ρ U (D ρ U f) t y +
  Z (ρ t) (timePotential U t) (Z (ρ t) (timePotential U t) (f t)) y +
  (1/2:ℝ) * gradientAction (ρ t) (D ρ U (timePotential U) t) (f t) y +
  D ρ U (timePotential U) t y * lap (ρ t) (f t) y

end ComplexFiberBundle.Geometry.Mabuchi.BB
end
