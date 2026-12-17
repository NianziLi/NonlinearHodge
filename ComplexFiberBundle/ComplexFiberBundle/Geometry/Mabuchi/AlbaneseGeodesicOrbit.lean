import ComplexFiberBundle.Geometry.Mabuchi.PotentialOrbitEmbedding
import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseClosedAction
import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseOrbitMoments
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
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.FixedMetric
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.Mabuchi

namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]


open ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
open ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.LieChart
open MeasureTheory InducedOrbit PotentialConnection
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn)

open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
variable {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T]
  {a : AlbaneseMap n Y V T}

open private realLie from ComplexFiberBundle.Geometry.Mabuchi.ClosedPolarizedAction

/-- The Albanese kernel orbit of a cscK metric is closed, complete
and totally geodesic, with the intrinsic harmonic-map equation equivalent
to the ambient Mabuchi equation. -/
theorem albaneseGeodesicOrbit [ConnectedSpace Y] [T2Space T] (B : KernelGroup a G)
    (ho : Kahler om)
    (r : ℝ) (hc : ∀ p : Patch n Y, ∀ x ∈ p.dom, ComplexFiberBundle.Geometry.KahlerFibrations.CscK.scalar (om p) x = r) :
    letI : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
    ∃ P : LieChart G.carrier G.model,
      P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,G.model) ∞ G.carrier ∧
      ∃ W : HolAction P n Y, (∀ g, W.back g = B.act g⁻¹) ∧
        W.stabilizer om = stabilizer B.action om ∧
        IsConnectedCompactForm G (W.stabilizer om) ∧
        (∀ q (p : Patch n Y) x, x ∈ p.dom → ComplexFiberBundle.Geometry.KahlerFibrations.CscK.scalar (formOrbit W om q p) x = r) ∧
        (∀ (η : Forms n Y) (h : H0 η om),
          letI : TopologicalSpace (MabuchiSpace η) := mabuchiPatchTopology η
          IsClosedEmbedding (W.j h)) ∧
        (∃ p : OrbitPresentation W om, letI := p.charts; CompleteLengthMetric p.g) ∧
        (letI : TopologicalSpace (PotentialSpace om) := PotentialOrbit.potentialPatchTopology om
         ∃ j : G.carrier ⧸ W.stabilizer om → PotentialSpace om,
           (∀ q, (j q).val = formOrbit W om q) ∧ IsClosedEmbedding j) ∧
        Nonempty (MomentMap W om) ∧
        ∃ R : P.RealForm (W.stabilizer om), GeodesicAndHarmonic W om R := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let _ : LieGroup 𝓘(ℝ,G.model) ∞ G.carrier := realLie G
  let _ : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model

  let _ : ConnectedSpace G.carrier := B.connected
  obtain ⟨P,hp,hp',W,hb,hs⟩ := closedAction B.action om
  have hf : IsConnectedCompactForm G (W.stabilizer om) := by
    rw [hs]
    exact (albaneseReductivity B ho ⟨r,hc⟩).1
  obtain ⟨D⟩ := exponential_nonempty P
  have hlift (g) : ∃ b, B.action.act b = W.back g := ⟨g⁻¹,(hb g).symm⟩
  obtain ⟨M⟩ := albaneseOrbitMoments B.action ho (show PresentsKernel a B.action from B.image)
    W hlift D
  have R : P.RealForm (W.stabilizer om) :=
    orbitRealForm G _ hf.2.1.1 hf.2.2.1 P hp hp'

  have hgeo := geodesicAndHarmonic W ho R M
  refine ⟨P,hp,W,hb,hs,hf,?_,
    fun _ h => W.j_isClosedEmbedding h,exists_completePresentation W ho hp,
    PotentialOrbit.potentialClosedEmbedding W hgeo,⟨M⟩,
    R,hgeo⟩
  intro q p x hx
  exact hc (move (W.back (rep q)) p) x hx


end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
