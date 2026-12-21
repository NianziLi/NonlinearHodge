import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianComplex
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianTrivialization
import NonlinearBKNMorphism.Geometry.Subfibrations.JointTangent

/-!
# Smoothness on the tangent bundle of a Cartesian pullback

Smoothness of a map into the tangent bundle of the fiber product
can be tested on its two components in the ambient product.
The base-change map need not be a submersion.
-/

open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian

universe u v w z a

variable {D B V : Type u} {M : Type a} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ,D) ∞ M]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]

  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]

variable (P : ComplexFiberBundleOver B V X S Y) (p : M → S)
    (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local notation "IM" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IE" => 𝓘(ℝ,D × V)

local notation "C" => Cartesian p P.f
local notation "TC" => TangentBundle IE C
local notation "TE" => ModelWithCorners.tangent IE
local notation "TD" => ModelWithCorners.tangent IM
local notation "TF" => ModelWithCorners.tangent IX

set_option maxHeartbeats 1300000

variable {G N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Y₀ : Type*} [TopologicalSpace Y₀] [TopologicalSpace N] [ChartedSpace Y₀ N]
    {IN : ModelWithCorners ℝ G Y₀}

omit [FiniteDimensional ℝ D] in
/-- Detect smoothness of a tangent family by its two projections. -/
theorem tangent_smooth_at :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ (q : N → TC) (z : N),
      ContMDiffAt IN TD ∞ (tangentMap IE IM («over» p P.f) ∘ q) z →
      ContMDiffAt IN TF ∞ (tangentMap IE IX (forget p P.f) ∘ q) z →
      ContMDiffAt IN TE ∞ q z := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro q z ha hb
  exact (smooth P p hp).tangent_smooth_at q z ha hb

end NonlinearBKNMorphism.Subfibrations.Cartesian
