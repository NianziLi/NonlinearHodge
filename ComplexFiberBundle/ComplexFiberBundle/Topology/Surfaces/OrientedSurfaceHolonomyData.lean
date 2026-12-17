import ComplexFiberBundle.Topology.Surfaces.FlatSurfaceDescent
import ComplexFiberBundle.Topology.Surfaces.OrientedEdgePresentation

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts
open NzLean.HolomorphicConnections.PolygonEdgePresentation hiding Flat
open NzLean.HolomorphicConnections.FlatPrincipalDeckDescent
open scoped Manifold

namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan

theorem relator_eval {g : ℕ} {G : Type} [Group G] (f : Letter g → G) :
    FreeGroup.lift f (relator g) =
      ((List.finRange g).map (fun i => commWord (f (i,false)) (f (i,true)))).prod := by
  unfold relator
  generalize List.finRange g = l
  induction l with
  | nil => simp [relOn]
  | cons i l ih => simp [relOn,commWord,ih]

theorem Presentation.holonomy_product {S G : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [Group G] {s : S} {g : ℕ} (P : Presentation s g) (ρ : PiOne s →* G) :
    ((List.finRange g).map (fun i =>
      commWord (ρ (loop (P.α (i,false)))) (ρ (loop (P.α (i,true)))))).prod = 1 := by
  simpa only [relator_eval] using P.holonomy_relator ρ

/-- Li and Sheng, proof of Lemma 3.23. The group can be any topological
group. The same positive polygon paths present the fundamental group and
determine the monodromy values for the flat quotient comparison. -/
theorem orientedSurfaceHolonomyData
    (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) ⊤ S] (g : ℕ)
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {ι : Type} (Z : FiberBundleCore ι S G) (flat : Flat Z)
    (principal : PrincipalChanges Z) (s : S)
    (genus : Module.finrank ℂ (periodSpace (FundamentalGroup S s)) = 2 * g) :
    ∃ (P : Presentation s g) (d : Descent Z s),
      FreeGroup.lift (fun i => d.ρ (loop (P.α i))) (relator g) = 1 := by
  obtain ⟨P⟩ := basedPresentation s genus
  obtain ⟨d⟩ := bundleDescent S G Z flat principal s
  exact ⟨P,d,P.holonomy_relator d.ρ⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
