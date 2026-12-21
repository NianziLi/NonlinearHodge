import NonlinearBKNMorphism.Geometry.Correspondence.HolomorphicInto
import NonlinearBKNMorphism.Geometry.Correspondence.TotalCoordinates
import NonlinearBKNMorphism.Geometry.Correspondence.DolbeaultModel

/-!
# Integrable quotient Dolbeault operators

The real tangent endomorphism comes from the given quotient operator.
Its smoothness and square need no separate hypotheses. The holomorphic
section criterion uses the same charted space as the projection.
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

local instance realFinite : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

theorem smooth_endomorphism : SmoothEndomorphism (dolbeaultJ P D).endomorphism :=
  fun p => smooth P D p

/-- Remark 2.6 in any complex coordinates for the reconstructed structure. -/
theorem holomorphic_iff (C : Cover (dolbeaultJ P D).endomorphism E)
    (u : SmoothSection B V P.f) :
    (∀ s, dbar P u D s = 0) ↔
      (letI := C.charts
       MDifferentiable 𝓘(ℂ,B) 𝓘(ℂ,E) u.map) :=
  (dbar_zero_iff_commutes P u D).trans
    (C.holomorphic_into_iff (u.smooth.mdifferentiable (by simp))).symm

theorem projection (C : Cover (dolbeaultJ P D).endomorphism E) :
    letI := C.charts
    MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) P.f :=
  C.holomorphic_base (P.smooth.mdifferentiable (by simp)) (dolbeaultJ P D).base

theorem atlas_iff :
    NijenhuisZero (dolbeaultJ P D).endomorphism ↔
      ∃ C : Cover (dolbeaultJ P D).endomorphism (Model (B × V)), C.Smooth :=
  integrability_iff (dolbeaultJ P D).square (smooth_endomorphism P D)

theorem adapted_atlas [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    (hn : NijenhuisZero (dolbeaultJ P D).endomorphism) :
    ∃ C : BaseCover (dolbeaultJ P D), C.toCover.Smooth := by
  obtain ⟨C,hC⟩ := (atlas_iff P D).mp hn
  obtain ⟨A,hA⟩ := baseCover_exists C
  exact ⟨A,hA hC⟩

end NonlinearBKNMorphism.Graphs.DolbeaultModel
