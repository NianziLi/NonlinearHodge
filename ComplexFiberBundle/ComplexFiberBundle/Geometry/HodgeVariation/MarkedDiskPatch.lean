import ComplexFiberBundle.Geometry.HodgeVariation.PatchShrinking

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

/-- The unmarked orbit patch at any given marked curve, with the moving
complex structure on its total space and with its original linear model. -/
theorem marked_disk_patch [Fintype ι] [T2Space X] [CompactSpace X]
    (D : CurveDisks X ι) (hm : DirectMark o m)
    (h : ComplexAtlas X) {g : ℕ} (hg : HasGenus X g) (h2 : 2 ≤ g) :
    let I := Fin (Module.finrank ℂ D.tangentAtlas.H1)
    ∃ (P : LocalDirections D I) (R : P.cover.Embeddings)
      (Q : PatchStructure R o m) (β : Module.Basis I ℂ D.tangentAtlas.H1),
      (∀ k, D.classMap (P.a k) = β k) ∧
      T2Space Q.toPatch.X ∧
      (letI := Q.totalCharts
       IsManifold 𝓘(ℂ,(I → ℂ) × ℂ) 1 Q.toPatch.X ∧
       ContMDiff 𝓘(ℂ,(I → ℂ) × ℂ) 𝓘(ℂ,I → ℂ) 1 Q.toPatch.p) ∧
      MovingCharts (family Q.toPatch) ∧
      HolomorphicMap Q.center ∧ HolomorphicMap Q.center.symm ∧
      (∀ s, Q.center (m s) = Q.toPatch.m Q.toPatch.center s) ∧
      ∃ L : ((ι → DiskAlgebra) × (I → ℂ)) ≃L[ℂ] ↥D.tangentAtlas.cocycles,
        ∀ x, L x = D.tangentAtlas.delta x.1 +
          ∑ i, x.2 i • D.cocycle (D.potential_is_primitive (P.a i)) := by
  obtain ⟨P,F,β,hβ,_,_,_,_,_,_,_,_,_,_,L,hL⟩ := marked_disk_system D h hg h2 hm
  obtain ⟨R,_,_,⟨Q⟩⟩ := patch_shrink F hm h hg h2 L hL
  exact ⟨P,R,Q,β,hβ,inferInstanceAs (T2Space (R.base × X)),
    ⟨Q.total_manifold,Q.projection_holomorphic⟩,Q.moving,Q.center_hol,
    Q.center_inv,fun _ => rfl,L,hL⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.ProductComparison
end
