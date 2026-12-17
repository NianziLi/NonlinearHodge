import ComplexFiberBundle.Topology.Surfaces.ObstructionClass
import ComplexFiberBundle.Geometry.WeilCriterion.PrincipalSections
open ComplexFiberBundle.Algebra.LieGroups
open NonlinearHodge.PaperGeometry

noncomputable section
open scoped unitInterval Manifold
open NzLean.HolomorphicConnections
open PolygonEdgePresentation hiding Flat
open FlatPrincipalDeckDescent
open PolygonFace hiding vertex attach
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open ComplexFiberBundle.Topology.Surfaces.DiskCuts
open ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
open NonlinearHodge.PaperGeometry.FlatCharts
namespace ComplexFiberBundle.Topology.Surfaces.Clutching
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S G ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Z : FiberBundleCore ι S G} {s : S} {g : ℕ}
  (P : Presentation s g)

/-- Existence of the positive clutching class for any principal bundle. -/
theorem principal_characteristic_exists [PathConnectedSpace G]
    (principal : PrincipalChanges Z)
    (v : Z.TotalSpace) (hv : Z.proj v = s) :
    ∃ c, Characteristic Z v P c := by
  obtain ⟨e,he⟩ := regular_reading g
  obtain ⟨τ,hτ,hb⟩ := principalRoseSection Z principal (graph P) (graph_vertex P) ⟨v,hv⟩
  obtain ⟨δ,hδ,hc⟩ := principalDiskSection Z principal (P.diskMap e) (diskRim 1) v
    (hv.trans (corner_projection P e he).symm)
  obtain ⟨f,hf,u,hu,h⟩ := P.polygonSectionTransition e he Z principal τ hτ δ hδ
  have h₁ : f 1 = 1 := by
    apply right_injective Z (δ (diskRim 1))
    rw [hf 1 (vtx (Letter g)) ((corner_projection P e he).trans (graph_vertex P).symm),
      hb,right_one,hc]
  let l : Path (1 : G) 1 :=
    ⟨⟨fun t => f (turn t),f.continuous.comp turn_continuous⟩,by simpa using h₁,by simpa using h₁⟩
  exact ⟨_,f,⟨e,he,⟨τ,δ,hτ,hb,hδ,hc,hf⟩,u,hu,h⟩,l,fun _ => rfl,rfl⟩

end ComplexFiberBundle.Topology.Surfaces.Clutching
end
