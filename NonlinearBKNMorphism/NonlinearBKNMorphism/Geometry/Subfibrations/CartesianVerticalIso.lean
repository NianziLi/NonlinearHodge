import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianHolomorphic
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianVertical
import NonlinearBKNMorphism.Geometry.Subfibrations.RelativeHolomorphicIso

/-!
# The holomorphic vertical isomorphism of base change

Remark 5.7. Both complex structures come from the given Dolbeault
operators. On their projection charts the Jacobian on vertical
vectors is exactly the canonical isomorphism of the fiber product.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Graphs.Hamiltonian
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)

namespace Cartesian

universe a

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (p : M → S) (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

attribute [local instance] baseChangeRank baseChangeReal

open Graphs
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.DolbeaultOperators

set_option maxHeartbeats 1200000

variable (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)

theorem vertical10_holomorphic (d : QuotientDbar P)
    (A : BaseCover (dolbeaultJ P d)) (hA : A.toCover.Smooth) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ (T : BaseCover (dolbeaultJ (bundle P p hp) (pullDbar P p hp hol d)))
      (hT : T.toCover.Smooth), VerticalAtlas.RelativeIso T hT A hA
        (forget p P.f) (vertical10 P p hp) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro T hT
  refine VerticalAtlas.relative_iso T hT A hA (forget p P.f) (vertical10 P p hp)
    ((smooth P p hp).right.mdifferentiable (by simp)) ?_ ?_
  · rw [pullDbar_J]
    exact (projections_pseudo P p hp hol (dolbeaultJ P d)).2
  · intro t a
    rfl

/-- The whole construction requires only a holomorphic base map and
integrability of the given quotient splitting. -/
theorem pullDbar_vertical_holomorphic (d : QuotientDbar P)
    (hd : BracketClosed B V (antiPlane P d)) :
    let hp := Suspension.real_smooth hol
    letI := atlas P p hp
    letI := manifold P p hp
    BracketClosed D V (antiPlane (bundle P p hp) (pullDbar P p hp hol d)) ∧
      ∃ (A : BaseCover (dolbeaultJ P d))
        (T : BaseCover (dolbeaultJ (bundle P p hp) (pullDbar P p hp hol d)))
        (hA : A.toCover.Smooth) (hT : T.toCover.Smooth),
        VerticalAtlas.RelativeIso T hT A hA (forget p P.f) (vertical10 P p hp) := by
  let hp := Suspension.real_smooth hol
  let _ := atlas P p hp
  let _ := manifold P p hp
  have hd' := pullDbar_integrable P p hp hol d hd
  obtain ⟨A,hA⟩ := DolbeaultModel.base_atlas P d hd
  obtain ⟨T,hT⟩ := DolbeaultModel.base_atlas (bundle P p hp) (pullDbar P p hp hol d) hd'
  exact ⟨hd',A,T,hA,hT,vertical10_holomorphic P p hp hol d A hA T hT⟩

end Cartesian
end NonlinearBKNMorphism.Subfibrations

