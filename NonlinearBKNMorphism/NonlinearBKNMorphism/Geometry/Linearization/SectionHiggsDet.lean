import NonlinearBKNMorphism.Geometry.Correspondence.FanoDeterminant
import NonlinearBKNMorphism.Geometry.Linearization.SectionHiggsStructure

/-!
The determinant cocycle in the degree computation is the determinant of
the transition matrices of the holomorphic tangent bundle.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}

local notation "IB" => 𝓘(ℝ,B)

open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Bochner Graphs.Hamiltonian
open NonlinearBKNMorphism.Vanishing Coupling Coupling.Global MeasureTheory

open VerticalDet


namespace VerticalDet

open Graphs Graphs.ComplexCoordinates Subfibrations

variable {D : QuotientDbar P} {θ : AlmostHiggsField P}
    (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)
    (k : FiberwiseKahlerMetric P)
    (u : SmoothSection B E P.f) (hu : IsHiggsSection P u D θ)
    (hθ : (realHiggs P θ).Integrable C.toCover)

/-- A determinant transition reads the frame at q in the frame at p. -/
theorem sectionHiggs_det :
    let F := C.sectionFrames hC hθ u hu
    ∀ p q x, x ∈ F.source p → x ∈ F.source q →
      (adaptedDet C hC k u hu).g p q x = LinearMap.det (F.core.coordChange q p x).toLinearMap := by
  let F := C.sectionFrames hC hθ u hu
  change ∀ p q x, x ∈ F.source p → x ∈ F.source q →
    (adaptedDet C hC k u hu).g p q x = LinearMap.det (F.core.coordChange q p x).toLinearMap
  intro p q x hp hq
  refine (adapted_transition C hC k u hu p q x hp hq).trans ?_
  apply congrArg LinearMap.det
  apply LinearMap.ext
  intro a
  obtain ⟨b,rfl⟩ := (F.frame q x hq).surjective a
  exact (congrArg (F.frame p x hp) ((F.frame q x hq).symm_apply_apply b)).trans
    (F.reads q p x hq hp b).symm

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
