import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedSegmentBridge
import ComplexFiberBundle.Geometry.Mabuchi.UniversalSegmentTest

noncomputable section
open Filter Set Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
namespace Component

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
    {ι : Type u} {L : LineAtlas n Y ι} {Ω η : Forms n Y} {U : TopologicalSpace.Opens Y}

open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Geometry.Mabuchi
open EndpointComparison
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

variable [CompactSpace Y] [T2Space Y]

/-- On a connected polarized manifold the integrated segment theorem gives a
liftable change of frame in the compact-open identity component. -/
theorem connected_orbit [ConnectedSpace Y]
    (ho : Kahler Ω) (hL : InChernClass L Ω)
    {c : ℝ} (hc : ∀ b : Patch n Y, ∀ x ∈ b.dom, CscK.scalar (Ω b) x = c)
    (he : Kahler η) (hη : InChernClass L η)
    (hd : ∃ d : ℝ, ∀ b : Patch n Y, ∀ x ∈ b.dom, CscK.scalar (η b) x = d) :
    letI := actionTopology (evalGroup (polarizedGroup L))
    ∃ g : polarizedGroup L, g ∈ connectedComponent (1 : polarizedGroup L) ∧
      pull g.val Ω = η := by
  let : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact (Coord n) Y
  let := actionTopology (evalGroup (polarizedGroup L))
  obtain ⟨G,r,l,A,e,hh,hg⟩ := polarizedGroupPresentation L
  let : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  have ht := transitive_of_segment_test A ho hL hc (segmentTest ho c)
  obtain ⟨g,h⟩ := ht η he hη hd
  refine ⟨e g.val,?_,by rw [← hg]; exact h⟩
  have hm := hh.continuous.mapsTo_connectedComponent (1 : G.carrier)
    (show g.val ∈ connectedComponent (1 : G.carrier) from g.property)
  rwa [map_one] at hm

end Component
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
