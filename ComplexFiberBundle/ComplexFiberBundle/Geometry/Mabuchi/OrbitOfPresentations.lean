import ComplexFiberBundle.Geometry.Mabuchi.FullOrbitFromSegments
import ComplexFiberBundle.Geometry.Mabuchi.UniversalSegmentTest

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit Orbit.LieChart Orbit.FixedMetric IntegralTransport PotentialConnection
open Homogeneous GeodesicTrace InducedOrbit MeasureTheory
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn)

namespace ComplexFiberBundle.Geometry.Mabuchi.FullOrbit
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y]
    [ConnectedSpace Y] [T2Space Y] {Ω : Forms n Y}


open Albanese OrbitMinimum EndpointComparison

/-- Both cscK loci and the harmonic forms on their flat suspensions.
The cscK metric is given. The remark on obtaining such a metric from
K-polystability concerns prior existence and is not used below. -/
theorem orbit_of_presentations (ho : Kahler Ω) {r : ℝ} (hc : scalarIs Ω r) :
    (∀ {ι : Type*} {L : LineAtlas n Y ι}
      {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
      (A : PolarizedAction L (complexFrame G)) (hL : InChernClass L Ω),
      PolarizedLocus A Ω r ∧ PolarizedSuspensions A ho hL hc) ∧
    (∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T]
      [T2Space T] {a : AlbaneseMap n Y V T}
      {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
      (B : KernelGroup a G),
      AlbaneseLocus B Ω r ∧ AlbaneseSuspensions B ho hc) := by
  exact fullOrbitFromSegments ho hc (segmentTest ho)

end ComplexFiberBundle.Geometry.Mabuchi.FullOrbit
end
