import NonlinearBKNMorphism.Cohomology.GraphDegree.TransgressedDegree
import NonlinearBKNMorphism.Geometry.Graphs.Morphism

/-!
# Graph degrees for smooth maps of complex fiber bundles

The graph differential in the ambient product is the real manifold
derivative. Fiber integration takes place over the actual fibers of P.
As in Proposition 6.14 the same reference frames and measures are used
on the source of both immersions.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Graphs NonlinearBKNMorphism.Bochner
open MeasureTheory

noncomputable section

namespace NonlinearBKNMorphism.GraphDegree

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}

variable (u : SmoothMorphism P Q) (ΩX : Z → TwoForm (B × W))

def mapDifferential (x : X) : (B × V) →ₗ[ℝ] B × W := u.d x

def graphDifferential (x : X) : (B × V) →ₗ[ℝ] (B × V) × (B × W) :=
  (mfderiv 𝓘(ℝ, B × V) ((𝓘(ℝ, B × V)).prod 𝓘(ℝ, B × W))
    (fun y => (u.graphMap y).val) x).toLinearMap

theorem graphDifferential_eq (x : X) :
    graphDifferential u x = graphLift (mapDifferential u x) := by
  apply LinearMap.ext
  intro v
  exact u.d_graph x v

abbrev Fiber (P : ComplexFiberBundleOver B V X S Y) (s : S) := {x : X // P.f x = s}

def pulled (s : S) (x : Fiber P s) : TwoForm (B × V) :=
  (ΩX (u.map x)).compLinearMap (mapDifferential u x)

def pulledGraph (s : S) (x : Fiber P s) : TwoForm (B × V) :=
  (productForm (pulled u ΩX s x) (ΩX (u.map x))).compLinearMap (graphDifferential u x)

theorem pulledGraph_eq :
    pulledGraph u ΩX = graphInduced (fun s (x : Fiber P s) => mapDifferential u x)
      (fun _ x => ΩX (u.map x)) := by
  funext s x
  rw [pulledGraph, graphDifferential_eq]
  rfl

variable [MeasurableSpace S] [MeasurableSpace X] {k n : ℕ}
  (F : FiberFrames (Fiber P) B (B × V) k)
  (ζ₁ ζ₂ : S → TwoForm B) (e : S → Module.Basis (Fin n) ℂ B) (μ : Measure S)

omit [MeasurableSpace S] in
/-- The form relation for a smooth map over S. -/
theorem morphism_subfib_transgressed_form :
    F.corrected (pulledGraph u ΩX) (ζ₁ + ζ₂) =
    (2 : ℝ)^k • (F.corrected (pulled u ΩX) ζ₁ + F.corrected (pulled u ΩX) ζ₂) := by
  rw [pulledGraph_eq]
  exact F.graph_transgressed_form _ _ _ _

/-- Proposition 6.14 in a frame for fiber integration. The vertical
holomorphic immersion hypothesis places no further restriction on the
identity, so the proof also applies to arbitrary smooth maps over S. -/
theorem morphism_subfib_transgressed_degree [CompactSpace S]
    [OpensMeasurableSpace S] [IsLocallyFiniteMeasure μ]
    (h₁ : Continuous (F.density e (pulled u ΩX) ζ₁))
    (h₂ : Continuous (F.density e (pulled u ΩX) ζ₂)) :
    degree μ e (F.corrected (pulledGraph u ΩX) (ζ₁ + ζ₂)) =
      2 ^ k * (degree μ e (F.corrected (pulled u ΩX) ζ₁) +
        degree μ e (F.corrected (pulled u ΩX) ζ₂)) := by
  rw [pulledGraph_eq]
  exact F.graph_degree_compact _ _ e μ ζ₁ ζ₂ h₁ h₂

end NonlinearBKNMorphism.GraphDegree
