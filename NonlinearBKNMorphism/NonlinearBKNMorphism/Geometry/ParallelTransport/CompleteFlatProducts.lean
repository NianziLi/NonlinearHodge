import NonlinearBKNMorphism.Geometry.ParallelTransport.PlaqueRadialPatch
import NonlinearBKNMorphism.Geometry.FlatBundles.FlatBiholomorphism
import NonlinearBKNMorphism.Geometry.FlatBundles.FlatAtlasEquivalence

/-! # From pointwise Frobenius charts to the geometric suspension

The whole-fiber atlas is derived by continuation; the inputs are
pointwise holomorphic normal forms and existence of the horizontal lifts.
-/

noncomputable section
open Set CategoryTheory
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts.PlaqueAtlas

universe u
variable {X B Y Z : ComplexManifold.{u}} {f : X.carrier → B.carrier}
  (P : PlaqueAtlas X B Z f)
  (split : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x)

private theorem radiusExists (b : B.carrier) : ∃ r, 0 < r ∧
    Metric.ball (chartAt B.model b b) r ⊆ (chartAt B.model b).target :=
  Metric.isOpen_iff.mp (chartAt B.model b).open_target
    ((chartAt B.model b) b) ((chartAt B.model b).map_source (mem_chart_source _ _))

private def radialAt (b : B.carrier) : RadialPatch B :=
  RadialPatch.ofBall b (radiusExists b).choose_spec.1 (radiusExists b).choose_spec.2

/-- Construct whole-fiber horizontal product charts from pointwise
horizontal charts and horizontal continuation. The model fiber is
identified holomorphically with each center fiber. -/
def horizontalProducts
    (hs : P.HorizontalFor split) (complete : P.HasPathLifts)
    (centers : ∀ b : B.carrier, CenterFiber X B Y f b) :
    HorizontalProducts X B Y f split B.carrier := by
  let R := radialAt (B := B)
  have eq (b : B.carrier) : (R b).center = b := rfl
  let F (b : B.carrier) : CenterFiber X B Y f (R b).center := (eq b).symm ▸ centers b
  let lifts (b : B.carrier) := RadialLifts.ofComplete P (R b) complete
  let compat := P.compatible_of_horizontalFor split hs
  exact {
    chart b := P.trivialization (R b) (F b) (lifts b) compat
    indexAt := id
    covers b := (eq b) ▸ (R b).center_mem
    forward b _ h := P.flatten_holomorphic (R b) (F b) (lifts b) h
    inverse b _ h := P.unflatten_holomorphic (R b) (F b) (lifts b) h.1
    horizontal b _ ht y v := P.unflatten_horizontal (R b) (F b) complete compat split hs ht y v }

/-- The preceding construction consumes ordinary local holomorphic bundle
trivializations only to identify the center fibers with the chosen model. -/
def horizontalProducts_of_trivializations
    (hs : P.HorizontalFor split) (complete : P.HasPathLifts)
    (d : ∀ _ : B.carrier, Bundle.Trivialization Y.carrier f)
    (covers : ∀ b, b ∈ (d b).baseSet)
    (forward : ∀ b x, x ∈ (d b).source → MDifferentiableAt 𝓘(ℂ,X.model)
      (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model)) (d b) x)
    (inverse : ∀ b q, q ∈ (d b).target → MDifferentiableAt
      (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model)) 𝓘(ℂ,X.model) (d b).toOpenPartialHomeomorph.symm q) :
    HorizontalProducts X B Y f split B.carrier :=
  P.horizontalProducts split hs complete
    (fun b => CenterFiber.ofTrivialization (d b) (covers b) (forward b) (inverse b))

end NonlinearHodge.PaperGeometry.FlatCharts.PlaqueAtlas
