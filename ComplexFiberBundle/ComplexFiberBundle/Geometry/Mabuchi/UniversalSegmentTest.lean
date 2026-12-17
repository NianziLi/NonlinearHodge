import ComplexFiberBundle.Geometry.Mabuchi.BBEnvelopeOrder
import ComplexFiberBundle.Geometry.Mabuchi.BergmanLocalKernel

noncomputable section
open MeasureTheory
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open OrbitMinimum
open IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open Equivariant HolomorphicVariation Orbit
namespace ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison

set_option maxHeartbeats 2400000
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y] {Ω : Forms n Y}

theorem segmentTest (hΩ : Kahler Ω) (r : ℝ) (P Q : Forms n Y) (p q : Y → ℝ)
    (hp : RepresentsForm Ω P p) (hq : RepresentsForm Ω Q q) :
    SegmentTest Ω P Q p q r :=
  BB.segmentTest_of_local_kernel (Bergman.local_kernel_limit n) hΩ hp hq r

end ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison
end