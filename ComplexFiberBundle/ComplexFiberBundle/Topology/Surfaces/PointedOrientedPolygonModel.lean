import ComplexFiberBundle.Topology.Surfaces.MarkedCellularClass
import ComplexFiberBundle.Topology.Surfaces.WordPolygonEquivalence

open NzLean.HolomorphicConnections.PolygonFace
open NzLean.HolomorphicConnections.FlatPrincipalDeckDescent
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open scoped Manifold

namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan

/-- Li and Sheng, proof of Lemma 3.23. Use the dimension of the actual
additive periods of the marked fundamental group to identify the genus.
The integral homology of S is computed in the transported finite cellular
decomposition. The target generator is tested by complex orientation at
each point of the open face. -/
theorem pointedOrientedPolygonModel {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ,ℂ) ⊤ S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    (s : S) {g : ℕ} (h : Module.finrank ℂ (periodSpace (FundamentalGroup S s)) = 2 * g) :
    ∃ (G : Space g .polygon ≃ₜ S) (A : PositiveDisk g)
      (u : H2 g .polygon .absolute) (v : CellularH2 G .absolute),
      G (.rim (vertex g)) = s ∧ PositiveOnFace G A ∧
      relative g .polygon u = qRelative g (diskClass g) ∧
      IntegralGenerator u ∧ ComplexFundamentalClass G A v ∧
      pushH2 G .absolute u = v := by
  obtain ⟨k,hk⟩ := markedComplexClass (S:=S)
  obtain ⟨G,A,u,v,hs,ha,hu,hgen,hv,he⟩ := hk s
  have : PathConnectedSpace (Space k .polygon) := (polygonTopology k).2.2
  have : PathConnectedSpace S := G.pathConnectedSpace
  have hkg := polygonGenus s h k G
  subst k
  exact ⟨G,A,u,v,hs,ha,hu,hgen,hv,he⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
