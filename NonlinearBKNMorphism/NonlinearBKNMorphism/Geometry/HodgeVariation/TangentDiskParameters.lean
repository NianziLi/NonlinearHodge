import NonlinearBKNMorphism.Geometry.HodgeVariation.PrescribedQuotientLifts
import NonlinearBKNMorphism.Geometry.HodgeVariation.TangentDiskSystem
import NonlinearBKNMorphism.Geometry.HodgeVariation.NoInfinitesimalAutomorphisms
import NonlinearBKNMorphism.Geometry.HodgeVariation.AnalyticMarkingRigidity

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

open SurfaceMarking
set_option maxHeartbeats 2400000

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type} [Fintype ι]

namespace CurveDisks
variable (D : CurveDisks X ι)
open SurfaceMarking.MarkedOrbit


open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

variable [CompactSpace X] [T2Space X] {g : ℕ}

/-- Injectivity and a Banach isomorphism for *any* prescribed basis lifts.
In particular the lifts may later come from geometric variations. -/
theorem tangent_parameters (h : ComplexAtlas X) (hg : HasGenus X g) (h2 : 2 ≤ g) :
    Function.Injective D.tangentAtlas.delta ∧
    FiniteDimensional ℂ D.tangentAtlas.H1 ∧
    ∀ (J : Type) [Fintype J] (b : Module.Basis J ℂ D.tangentAtlas.H1)
      (v : J → ↥D.tangentAtlas.cocycles),
      (∀ i, (LinearMap.range D.tangentAtlas.delta.toLinearMap).mkQ (v i) = b i) →
      ∃ L : ((ι → DiskAlgebra) × (J → ℂ)) ≃L[ℂ] ↥D.tangentAtlas.cocycles,
        ∀ x, L x = D.tangentAtlas.delta x.1 + ∑ i, x.2 i • v i := by
  let _ : ConnectedSpace X := hg.1
  have hi := D.delta_injective h (geometricGenusOfSurfaceGenus h hg h2)
  exact ⟨hi,D.finite_tangent_cohomology,fun _ _ b v hv =>
    prescribed_lifts D.tangentAtlas.delta hi b v hv⟩

/-- The local model of the augmented derivative exists on every
compact curve of genus at least two. -/
theorem linear_parameters (h : ComplexAtlas X) (hg : HasGenus X g) (h2 : 2 ≤ g) :
    ∃ (n : ℕ) (v : Fin n → ↥D.tangentAtlas.cocycles)
      (L : ((ι → DiskAlgebra) × (Fin n → ℂ)) ≃L[ℂ] ↥D.tangentAtlas.cocycles),
      ∀ x, L x = D.tangentAtlas.delta x.1 + ∑ i, x.2 i • v i := by
  obtain ⟨_,hf,hs⟩ := D.tangent_parameters h hg h2
  let _ : FiniteDimensional ℂ D.tangentAtlas.H1 := hf
  let b := Module.finBasis ℂ D.tangentAtlas.H1
  choose v hv using fun i =>
    (LinearMap.range D.tangentAtlas.delta.toLinearMap).mkQ_surjective (b i)
  obtain ⟨L,hL⟩ := hs _ b v hv
  exact ⟨_,v,L,hL⟩

end CurveDisks

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
