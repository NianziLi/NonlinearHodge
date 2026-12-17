import ComplexFiberBundle.Geometry.Mabuchi.FullOrbitAfterTransitivity
import ComplexFiberBundle.Geometry.Mabuchi.TransitiveFromSegments
import ComplexFiberBundle.Geometry.Mabuchi.MabuchiTotalScalar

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

/-- Every cscK metric represented by a potential in the given class has
the same constant. This does not need transitivity of the group action. -/
theorem constant_of_class (ho : Kahler Ω) {r : ℝ} (hc : scalarIs Ω r)
    {η : Forms n Y} (hη : PotentialClass Ω η) (hsc : cscK η) : scalarIs η r := by
  obtain ⟨u,hu,he⟩ := hη.2.2
  obtain ⟨v,hv,he'⟩ := (potentialClass_self ho).2.2
  obtain ⟨s,hs⟩ := hsc
  have hsr : s = r := KEnergy.same_scalar ho hη.2.1 ho hu hv he he' hs hc
  exact hsr ▸ hs

/-- Both group presentations, assuming the integrated segment estimates.
The metric is given. The Yau–Tian–Donaldson remark on its existence from
K-polystability is contextual and is not used in the argument. -/
theorem fullOrbitFromSegments (ho : Kahler Ω) {r : ℝ} (hc : scalarIs Ω r)
    (hseg : ∀ r P Q p q, RepresentsForm Ω P p → RepresentsForm Ω Q q →
      SegmentTest Ω P Q p q r) :
    (∀ {ι : Type*} {L : LineAtlas n Y ι}
      {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
      (A : PolarizedAction L (complexFrame G)) (hL : InChernClass L Ω),
      PolarizedLocus A Ω r ∧ PolarizedSuspensions A ho hL hc) ∧
    (∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T]
      [T2Space T] {a : AlbaneseMap n Y V T}
      {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
      (B : KernelGroup a G),
      AlbaneseLocus B Ω r ∧ AlbaneseSuspensions B ho hc) := by
  constructor
  · intro ι L G _ _ A hL
    obtain ⟨hh,hg⟩ := (fullOrbitAfterTransitivity ho hc).1 A hL
    refine ⟨hg ?_,hh⟩
    let : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
    intro η hη hsc
    obtain ⟨u,hu,he⟩ := hη.2.2
    exact polarized_transitive_of_segments A ho hL (v := u) ⟨hu,hη.2.1,he⟩ hc
      (constant_of_class ho hc hη hsc) (hseg r)
  · intro V T _ _ _ _ a G _ _ B
    obtain ⟨hh,hg⟩ := (fullOrbitAfterTransitivity.{0} ho hc).2 B
    refine ⟨hg ?_,hh⟩
    intro η hη hsc
    obtain ⟨u,hu,he⟩ := hη.2.2
    exact albanese_transitive_of_segments B ho (v := u) ⟨hu,hη.2.1,he⟩ hc
      (constant_of_class ho hc hη hsc) (hseg r)

end ComplexFiberBundle.Geometry.Mabuchi.FullOrbit
end
