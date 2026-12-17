import ComplexFiberBundle.Geometry.HodgeVariation.MarkedMotion
import ComplexFiberBundle.Geometry.HodgeVariation.MovingInclusion

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion
open SurfaceMarking SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedPoints
open SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate

set_option maxHeartbeats 2400000

/-- Disk deformations with a holomorphic total space and marked central fiber.
The charted space on the total space is the moving atlas. -/
theorem marked_disk_system {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [CompactSpace X] [T2Space X] {ι : Type} [Fintype ι] (D : CurveDisks X ι)
    (h : ComplexAtlas X) {g : ℕ} (hg : HasGenus X g) (h2 : 2 ≤ g)
    {S : Type*} [TopologicalSpace S] [ChartedSpace SurfaceMarking.Plane S]
    {o : SurfaceOrientation S} {m : S ≃ₜ X} (hm : DirectMark o m) :
    let I := Fin (Module.finrank ℂ D.tangentAtlas.H1)
    ∃ (P : LocalDirections D I) (R : P.cover.Embeddings)
      (β : Module.Basis I ℂ D.tangentAtlas.H1),
      (∀ k, D.classMap (P.a k) = β k) ∧
      PathConnectedSpace R.base ∧
      (letI := R.totalCharts
       IsManifold 𝓘(ℂ,(I → ℂ) × ℂ) 1 (R.base × X) ∧
       ContMDiff 𝓘(ℂ,(I → ℂ) × ℂ) 𝓘(ℂ,I → ℂ) 1 R.projection ∧
       ∀ b, ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,(I → ℂ) × ℂ) 1
         (Subtype.val : Fiber R.projection b → R.base × X)) ∧
      (∀ b, ComplexAtlas (Fiber R.projection b)) ∧
      (∀ b, DirectMark o (R.marking m b)) ∧
      Continuous (fun z : R.base × S => (R.marking m z.1 z.2).val) ∧
      Continuous (fun z : R.base × X => m.symm z.2) ∧
      (∀ b s, m.symm (R.marking m b s).val.2 = s) ∧
      MovingCharts (R.curveFamily m) ∧
      HolomorphicMap (R.includeFiber R.origin) ∧
      HolomorphicMap (R.includeFiber R.origin).symm ∧
      ∃ L : ((ι → DiskAlgebra) × (I → ℂ)) ≃L[ℂ] ↥D.tangentAtlas.cocycles,
        ∀ x, L x = D.tangentAtlas.delta x.1 +
          ∑ i, x.2 i • D.cocycle (D.potential_is_primitive (P.a i)) := by
  obtain ⟨P,T,β,hβ,_,_,_,hL⟩ := moving_chart_system D h hg h2
  obtain ⟨R,_,_,hp,ht,ha,hd,hc,hi,he,hM,h₁,h₂⟩ := T.marked_deformation hm
  exact ⟨P,R,β,hβ,hp,⟨ht.1,ht.2,R.fiber_inclusion_holomorphic⟩,ha,hd,hc,hi,he,hM,h₁,h₂,hL⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion
end
