import ComplexFiberBundle.Geometry.Mabuchi.OrbitOfPresentations
import ComplexFiberBundle.Geometry.Mabuchi.AlbanesePresentation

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

/-- The polarized group and the identity component of the Albanese
kernel both carry the required Lie structures. Each action is the
original point action via the indicated topological group isomorphism.
In each case the normalized cscK locus is the whole homogeneous orbit,
and reductive flat suspensions admit the stated harmonic forms. -/
theorem polarizedMabuchiOrbit (ho : Kahler Ω) {r : ℝ} (hc : scalarIs Ω r) :
    (∀ {ι : Type*} {L : LineAtlas n Y ι} (hL : InChernClass L Ω),
      letI := actionTopology (evalGroup (polarizedGroup L))
      ∃ (G : ComplexManifold.{0}) (_ : Group G.carrier)
        (_ : LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier) (A : PolarizedAction L (complexFrame G))
        (e : G.carrier ≃* polarizedGroup L),
        IsHomeomorph e ∧ (∀ g, A.act g = (e g).val) ∧
        PolarizedLocus A Ω r ∧ PolarizedSuspensions A ho hL hc) ∧
    (∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T]
      [T2Space T] (a : AlbaneseMap n Y V T),
      letI := actionTopology (evalGroup a.kernel)
      ∃ (G : ComplexManifold.{0}) (_ : Group G.carrier)
        (_ : LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier) (B : KernelGroup a G)
        (e : G.carrier ≃* a.kernel),
        IsHomeomorph e ∧ (∀ g, B.act g = (e g).val) ∧
        AlbaneseLocus B Ω r ∧ AlbaneseSuspensions B ho hc) := by
  constructor
  · intro ι L hL
    let := actionTopology (evalGroup (polarizedGroup L))
    obtain ⟨G,g,h,A,e,he,ha⟩ := polarizedPresentation L
    exact ⟨G,g,h,A,e,he,ha,(orbit_of_presentations ho hc).1 A hL⟩
  · intro V T _ _ _ _ a
    let := actionTopology (evalGroup a.kernel)
    obtain ⟨G,g,h,B,e,he,hb⟩ := a.kernelPresentation
    exact ⟨G,g,h,B,e,he,hb,(orbit_of_presentations.{0} ho hc).2 B⟩

end ComplexFiberBundle.Geometry.Mabuchi.FullOrbit
end
