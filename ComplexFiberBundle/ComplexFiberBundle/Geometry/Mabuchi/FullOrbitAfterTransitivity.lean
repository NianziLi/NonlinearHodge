import ComplexFiberBundle.Geometry.Mabuchi.FullOrbitSuspension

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

open Albanese

/-- The harmonic conclusion is independent of transitivity. The latter
is precisely the missing input for identifying the entire cscK locus. -/
theorem fullOrbitAfterTransitivity (ho : Kahler Ω) {r : ℝ} (hc : scalarIs Ω r) :
    (∀ {ι : Type*} {L : LineAtlas n Y ι}
      {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
      (A : PolarizedAction L (complexFrame G)) (hL : InChernClass L Ω),
      PolarizedSuspensions A ho hL hc ∧
      ((letI : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
        ∀ η, PotentialClass Ω η → cscK η →
        ∃ g : (identityManifold G).carrier, pull (A.act (Subtype.val g)) Ω = η) → PolarizedLocus A Ω r)) ∧
    (∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T]
      [T2Space T] {a : AlbaneseMap n Y V T}
      {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
      (B : KernelGroup a G),
      AlbaneseSuspensions B ho hc ∧
      ((∀ η, PotentialClass Ω η → cscK η → ∃ g : G.carrier, pull (B.act g) Ω = η) → AlbaneseLocus B Ω r)) := by
  constructor
  · intro ι L G _ _ A hL
    exact ⟨polarizedSuspensions A ho hL hc,polarizedLocus_of_transitive A ho hL hc⟩
  · intro V T _ _ _ _ a G _ _ B
    exact ⟨albaneseSuspensions B ho hc,albaneseLocus_of_transitive B ho hc⟩

end ComplexFiberBundle.Geometry.Mabuchi.FullOrbit
end
