import NonlinearBKNMorphism.Geometry.Correspondence.RealizedFields
import NonlinearBKNMorphism.Geometry.Correspondence.VerticalContractions

/-!
# A Higgs bundle from an integrable tensor in a complex atlas

The horizontal lift supplies submersivity. The complex coordinates need
only satisfy the two tensor equations on constant base vectors.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Realized

open ComplexCoordinates NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

attribute [local instance] realModel realTower
set_option maxHeartbeats 700000

variable {S : ComplexManifold.{0}} {V X Y E : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (S.model × V) X] [IsManifold 𝓘(ℝ, S.model × V) ∞ X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {P : ComplexFiberBundleOver S.model V X S.carrier Y} {I : TotalJ P}
    (C : Cover I.endomorphism E) (T : HiggsTensor P)

    (H : Horizontal P) (h : T.Integrable C)

def object : HiggsMorphisms.Object S :=
  VerticalContractions.object C.realized S (proj C) (tensor C T) P.surjective
    (submersive C H) (vertical C T) (components_hol C T h) (components_commute C T h)

theorem object_projection (x : X) :
    (object C T H h).projection (C.identify x) = P.f x := rfl

theorem object_field (x : X) (b : S.model) :
    (object C T H h).theta (C.identify x) b =
      realD (S.model × V) C.realized.model C.identify x (T.theta x b).val := rfl

end NonlinearBKNMorphism.Graphs.Realized
