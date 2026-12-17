import ComplexFiberBundle.Topology.Surfaces.ObstructionClass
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

variable {S G ι U : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Z : FiberBundleCore ι S G} {s : S} {g : ℕ}
  [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  {q : U →* G}
  (d : Descent Z s) (P : Presentation s g) (e : Disk g ≃ₜ RoundDisk)

variable [PathConnectedSpace G] [SimplyConnectedSpace U]

theorem obstruction_formula
    (flat : Flat Z) (principal : PrincipalChanges Z)
    (hq : IsCoveringMap q) :
    ∃ c : FundamentalGroup G 1,
      (∀ x, Characteristic Z (d.σ d.x₀) P x ↔ x = c) ∧
      (∀ w : Letter g → U, (∀ i, q (w i) = d.ρ (loop (P.α i))) →
        (endpointKernelEquiv q hq c).val = FreeGroup.lift w (relator g)) := by
  have hv : Z.proj (d.σ d.x₀) = s := (d.horizontal.1 _).trans d.hx₀
  obtain ⟨c,hc⟩ := characteristic_exists P flat principal _ hv
  refine ⟨c,fun x => ⟨fun hx => ?_,fun h => h.symm ▸ hc⟩,
    characteristic_endpoint d P principal hq c hc⟩
  choose w hw using fun i : Letter g => groupCoverSurjective q hq (d.ρ (loop (P.α i)))
  apply (endpointKernelEquiv q hq).injective
  exact Subtype.ext ((characteristic_endpoint d P principal hq x hx w hw).trans
    (characteristic_endpoint d P principal hq c hc w hw).symm)

/-- The class is the based clutching obstruction of the bundle, defined
without reference to the representation. All choices of the two sections
in the construction give the same class, and all choices of lifts give
the indicated positive product in the kernel. -/
theorem flatSurfaceClassLiftedRelator [T2Space S] [CompactSpace S]
    [ConnectedSpace S] [IsManifold 𝓘(ℂ,ℂ) ⊤ S]
    (Z : FiberBundleCore ι S G) (flat : Flat Z) (principal : PrincipalChanges Z)
    (s : S) (g : ℕ)
    (genus : Module.finrank ℂ (periodSpace (FundamentalGroup S s)) = 2 * g)
    (q : U →* G) (hq : IsCoveringMap q) :
    ∃ (P : Presentation s g) (d : Descent Z s) (c : FundamentalGroup G 1),
      (∀ x, Characteristic Z (d.σ d.x₀) P x ↔ x = c) ∧
      ((List.finRange g).map (fun i =>
        commWord (d.ρ (loop (P.α (i,false)))) (d.ρ (loop (P.α (i,true)))))).prod = 1 ∧
      (∃ w : Letter g → U, ∀ i, q (w i) = d.ρ (loop (P.α i))) ∧
      ∀ w : Letter g → U, (∀ i, q (w i) = d.ρ (loop (P.α i))) →
        (endpointKernelEquiv q hq c).val =
          ((List.finRange g).map (fun i => commWord (w (i,false)) (w (i,true)))).prod := by
  obtain ⟨P,d,_⟩ := orientedSurfaceHolonomyData S g G Z flat principal s genus
  obtain ⟨c,hc,he⟩ := obstruction_formula d P flat principal hq
  choose w hw using fun i : Letter g => groupCoverSurjective q hq (d.ρ (loop (P.α i)))
  exact ⟨P,d,c,hc,P.holonomy_product d.ρ,⟨w,hw⟩,
    fun u hu => (he u hu).trans (relator_eval u)⟩

end ComplexFiberBundle.Topology.Surfaces.Clutching
end
