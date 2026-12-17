import ComplexFiberBundle.Geometry.ParallelTransport.FlatFirstIntegral
import ComplexFiberBundle.Geometry.FlatBundles.CompleteBundleCategory

/-! # Complete flat bundles directly from their original holomorphic lifts -/

noncomputable section

open CategoryTheory
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts.CompleteBundle

variable {X B Y : ComplexManifold} {ι V : Type}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SecondCountableTopology V]
  {f : X.carrier → B.carrier} {U : CoverDolbeault.OpenCover X.carrier ι}
  (k : AdaptedFrames.Atlas (E := X.model) (B := B.model) f U V)
  (σ : k.HolomorphicLift)

/-- A complete flat lift in original holomorphic bundle charts supplies
the geometric object of the nonlinear Riemann–Hilbert equivalence.
The local first integrals are constructed from flatness. -/
def ofFlatHolomorphicLift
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
    (complete : PlaqueAtlas.SmoothComplete σ.val) : CompleteBundle B where
  total := X
  fiber := Y
  transverse := PeriodCoordinates.vectorComplexManifold V
  projection := ⟨f, k.holomorphic⟩
  lift := σ.val
  firstIntegral x := Classical.choice (flat_firstIntegral k σ inverseHol flat x)
  trivialization := triv
  covers := covers
  forward := forward
  inverse := inverse
  complete := complete

end NonlinearHodge.PaperGeometry.FlatCharts.CompleteBundle
