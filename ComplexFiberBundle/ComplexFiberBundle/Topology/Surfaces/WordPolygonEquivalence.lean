import ComplexFiberBundle.Topology.Surfaces.BlockAngles
import ComplexFiberBundle.Topology.Surfaces.ReparametrizedFilling
import ComplexFiberBundle.Topology.Surfaces.WordSurfacePeriodRank

noncomputable section
open scoped unitInterval
open NzLean.HolomorphicConnections
open PolygonFace
open PolygonEdgePresentation
open FlatPrincipalDeckDescent
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- The radial formula gives the image of each radius with the original
clock, even on the extra interval over the constant part of the word. -/
theorem wordPolygonEquivalence (g : ℕ) :
    ∃ (e : PolygonFace.Disk g ≃ₜ RoundDisk) (a : I → I)
      (f : Surface g ≃ₜ Space g .polygon), RegularReading g e ∧
      Continuous a ∧ Monotone a ∧ a 0 = 0 ∧ a 1 = 1 ∧
      f (PolygonEdgePresentation.vertex g) = Space.rim (PolygonFace.vertex g) ∧
      (∀ z, f (incl (boundary g) z) = polygonRose g z) ∧
      f (Tube.r ⟨()⟩) = projects e ⟨0,Metric.mem_closedBall_self zero_le_one⟩ ∧
      ∀ t r, f (Tube.span (PolygonEdgePresentation.attach (boundary g)) tip
        (PolygonEdgePresentation.edge () t) r) = projects e (fillRay a t r) := by
  have : T2Space (Space g .polygon) := (polygonTopology g).2.1
  obtain ⟨e,he⟩ := regular_reading g
  obtain ⟨a,hc,hm,h₀,h₁,ha⟩ :=
    reading_parameter (projects e) (tracks_reading _ he) (reading_zero _ he)
  have hD : Function.Surjective (projects e) :=
    (chart_surjective g .polygon).comp e.symm.surjective
  obtain ⟨f,hf,ht,hs⟩ := filledEquiv (boundary g) (polygonRose g)
    (polygonRose_injective g) (projects e) hD (project_fibre e he.2.2)
    (boundary_range _ he) a hc hm h₀ h₁ ha
  exact ⟨e,a,f,he,hc,hm,h₀,h₁,(hf _).trans (polygonRose_vertex g),hf,ht,hs⟩

theorem polygonPeriods (g : ℕ) :
    Module.finrank ℂ (periodSpace (FundamentalGroup (Space g .polygon)
      (Space.rim (PolygonFace.vertex g)))) = 2 * g := by
  obtain ⟨_,_,f,_,_,_,_,_,hv,_⟩ := wordPolygonEquivalence g
  obtain ⟨_,_,_,e,_⟩ := edgePresentation g
  exact surfacePeriodRank (((baseHomeoEquiv f hv).symm.trans
    (orderCorrection (PolygonEdgePresentation.vertex g))).trans e.symm)

theorem polygonGenus {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    (s : S) {g : ℕ}
    (h : Module.finrank ℂ (periodSpace (FundamentalGroup S s)) = 2 * g)
    (k : ℕ) (f : Space k .polygon ≃ₜ S) : k = g := by
  obtain ⟨_,_,e,_⟩ := wordPolygonEquivalence k
  exact wordGenusUnique s h k (e.trans f)

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
