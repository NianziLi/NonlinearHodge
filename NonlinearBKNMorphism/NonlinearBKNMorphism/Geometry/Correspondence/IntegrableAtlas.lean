import NonlinearBKNMorphism.Geometry.Correspondence.QuotientAtlas
import NonlinearBKNMorphism.Geometry.Correspondence.DolbeaultInvolutive

/-!
# From involutivity to holomorphic sections

The bracket condition is on the inverse image of the given quotient
splitting. In particular, the section criterion and the projection use
one and the same integrable complex structure on the total space.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.DolbeaultModel

open Sections TopologicalSpace ComplexCoordinates
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)

open ComplexFiberBundle.Geometry.DolbeaultOperators

variable (D : QuotientDbar P)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

local instance integrableFinite : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

theorem nijenhuis_iff :
    BracketClosed B V (antiPlane P D) ↔
      NijenhuisZero (dolbeaultJ P D).endomorphism :=
  integrable_iff P D

/-- The original bracket test is necessary and sufficient. -/
theorem cover_iff :
    BracketClosed B V (antiPlane P D) ↔
      ∃ C : Cover (dolbeaultJ P D).endomorphism (Model (B × V)), C.Smooth :=
  (nijenhuis_iff P D).trans (atlas_iff P D)

/-- An adapted atlas with the original base charts. -/
theorem base_atlas [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    (h : BracketClosed B V (antiPlane P D)) :
    ∃ C : BaseCover (dolbeaultJ P D), C.toCover.Smooth :=
  adapted_atlas P D ((nijenhuis_iff P D).mp h)

/-- Remark 2.6 for any integrable quotient operator, including a
bundle given with only a real model on its fibers. -/
theorem holomorphic_sections (h : BracketClosed B V (antiPlane P D)) :
    ∃ C : Cover (dolbeaultJ P D).endomorphism (Model (B × V)), C.Smooth ∧
      (letI := C.charts
       IsManifold 𝓘(ℂ,Model (B × V)) 1 X ∧
       MDifferentiable 𝓘(ℂ,Model (B × V)) 𝓘(ℂ,B) P.f) ∧
      ∀ u : SmoothSection B V P.f, (∀ s, dbar P u D s = 0) ↔
        (letI := C.charts
         MDifferentiable 𝓘(ℂ,B) 𝓘(ℂ,Model (B × V)) u.map) := by
  obtain ⟨C,hC⟩ := (cover_iff P D).mp h
  exact ⟨C,hC,⟨C.manifold,projection P D C⟩,holomorphic_iff P D C⟩

end NonlinearBKNMorphism.Graphs.DolbeaultModel
