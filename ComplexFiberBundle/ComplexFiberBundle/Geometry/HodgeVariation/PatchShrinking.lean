import ComplexFiberBundle.Geometry.HodgeVariation.PatchOrbit
import ComplexFiberBundle.Geometry.HodgeVariation.CentralGroupAction

noncomputable section
open Filter Topology Set TopologicalSpace
open scoped ContDiff Manifold
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.ProductComparison
open DiskMotion DiskMotion.LocalDirections
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates SurfaceMarking
open SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedGluing SurfaceMarking.MarkedOrbit
open SurfaceMarking.MarkedPatch SurfaceMarking.MarkedAtlas

universe u v
variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ : Type} {D : CurveDisks X ι}
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {M : Cover D B κ} {E : M.Embeddings}
  {S : Type v} [TopologicalSpace S] [ChartedSpace SurfaceMarking.Plane S]
  {o : SurfaceOrientation S} {m : S ≃ₜ X}

set_option maxHeartbeats 2400000

namespace PatchStructure
variable [CompleteSpace B] (Q : PatchStructure E o m)

abbrev totalCharts : ChartedSpace (B × ℂ) Q.toPatch.X := E.totalCharts

theorem total_manifold :
    letI := Q.totalCharts
    IsManifold 𝓘(ℂ,B × ℂ) 1 Q.toPatch.X := E.total_manifold

theorem projection_holomorphic :
    letI := Q.totalCharts
    ContMDiff 𝓘(ℂ,B × ℂ) 𝓘(ℂ,B) 1 Q.toPatch.p := E.projection_holomorphic

theorem moving : MovingCharts (family Q.toPatch) := E.moving_charts m

def center : X ≃ₜ Fiber Q.toPatch.p Q.toPatch.center := E.includeFiber E.origin

theorem center_hol : HolomorphicMap Q.center := E.central_forward

theorem center_inv : HolomorphicMap Q.center.symm := E.central_inverse

end PatchStructure

theorem extract_germ {J : Type} [Fintype J] {P : LocalDirections D J} (F : P.cover.Embeddings)
    (h : LocalAction F) : Nonempty (ActionGerm F) := by
  obtain ⟨d,p,he,U,hu,ho,hl,ha,hor⟩ := h
  exact ⟨⟨d,p,he,U,ho,mem_of_mem_nhds hu,hl,ha,hor⟩⟩

variable [Fintype ι] [T2Space X] [CompactSpace X] {g : ℕ}

theorem patch_shrink
    {P : LocalDirections D (Fin (Module.finrank ℂ D.tangentAtlas.H1))}
    (F : P.cover.Embeddings) (hm : DirectMark o m)
    (h : ComplexAtlas X) (hg : HasGenus X g) (h2 : 2 ≤ g)
    (L : ((ι → DiskAlgebra) × (Fin (Module.finrank ℂ D.tangentAtlas.H1) → ℂ))
        ≃L[ℂ] ↥D.tangentAtlas.cocycles)
    (hL : ∀ x, L x = D.tangentAtlas.delta x.1 +
      ∑ k, x.2 k • D.cocycle (D.potential_is_primitive (P.a k))) :
    ∃ R : P.cover.Embeddings, R.e = F.e ∧ R.V ⊆ F.V ∧ Nonempty (PatchStructure R o m) := by
  obtain ⟨F',he,hs,_,ha⟩ := F.small_ball
  obtain ⟨H⟩ := extract_germ F' (local_action F' h hg h2 L hL)
  exact ⟨H.model,he,H.region_sub.trans hs,⟨H.patchStructure hm ha⟩⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.ProductComparison
end
