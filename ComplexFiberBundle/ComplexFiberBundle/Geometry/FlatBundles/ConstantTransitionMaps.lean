import ComplexFiberBundle.Geometry.ParallelTransport.CompleteFlatLift
import ComplexFiberBundle.Geometry.FlatBundles.FlatComparisonCharts

open CategoryTheory
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts
open scoped Manifold

namespace NzLean.HolomorphicConnections

/-- Li–Sheng, Proposition 3.19. The horizontal product atlas of a complete
flat holomorphic connection has locally constant transitions in Aut(Y).
The connected component of an overlap point works for every fiber point. -/
theorem proposition319
    {X B Y : ComplexManifold} {ι V : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SecondCountableTopology V]
    {f : X.carrier → B.carrier} {U : CoverDolbeault.OpenCover X.carrier ι}
    (k : AdaptedFrames.Atlas (E := X.model) (B := B.model) f U V)
    (σ : k.HolomorphicLift)
    (inverseHol : ∀ i (x : U.U i), MDifferentiableAt (𝓘(ℂ,B.model).prod 𝓘(ℂ,V)) 𝓘(ℂ,X.model)
      (k.chart i).symm (k.chart i x.val))
    (flat : FlatInAdaptedCharts k σ)
    (triv : ∀ _ : B.carrier, Bundle.Trivialization Y.carrier f)
    (covers : ∀ b, b ∈ (triv b).baseSet)
    (forward : ∀ b x, x ∈ (triv b).source → MDifferentiableAt 𝓘(ℂ,X.model)
      (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model)) (triv b) x)
    (inverse : ∀ b q, q ∈ (triv b).target →
      MDifferentiableAt (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model)) 𝓘(ℂ,X.model)
        (triv b).toOpenPartialHomeomorph.symm q)
    (complete : PlaqueAtlas.SmoothComplete σ.val) :
    ∃ A : HorizontalProducts X B Y f σ.val B.carrier,
      ∀ i j, IsLocallyConstant (fun b : ↥(A.core.baseSet i ∩ A.core.baseSet j) =>
        transitionIso Y A.core A.fiberHolomorphic i j b.val b.property) := by
  let A : HorizontalProducts X B Y f σ.val B.carrier :=
    (CompleteBundle.ofFlatHolomorphicLift k σ inverseHol flat
      triv covers forward inverse complete).horizontalProducts
  refine ⟨A, ?_⟩
  intro i j
  let : NormedSpace ℝ B.model := NormedSpace.restrictScalars ℝ ℂ B.model
  let : LocallyConnectedSpace B.carrier :=
    ChartedSpace.locallyConnectedSpace B.model B.carrier
  let : LocallyConnectedSpace ↥(A.core.baseSet i ∩ A.core.baseSet j) :=
    ((A.core.isOpen_baseSet i).inter (A.core.isOpen_baseSet j)).locallyConnectedSpace
  apply IsLocallyConstant.of_constant_on_connected_components
  intro x z hz
  apply CategoryTheory.Iso.ext
  apply ComplexManifold.HolomorphicMap.ext
  intro y
  exact (A.flat i j y).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent hz mem_connectedComponent

end NzLean.HolomorphicConnections
