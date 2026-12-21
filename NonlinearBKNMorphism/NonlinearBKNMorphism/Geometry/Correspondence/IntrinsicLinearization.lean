import NonlinearBKNMorphism.Geometry.Correspondence.IntegrableAtlas
import NonlinearBKNMorphism.Geometry.Linearization.SectionHiggsStructure

/-!
# Linearization along every Higgs section

The scalar bracket test supplies the complex atlas used in the
linearization. One ambient choice works simultaneously for every
Higgs section of the given pair.
-/

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Graphs.BaseCover
open ComplexCoordinates Linearization Linearization.Curved

set_option maxHeartbeats 800000

universe u v w z
variable {B V : Type u} {X : Type v} {S : Type w}
  {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {D : QuotientDbar P} {θ : AlmostHiggsField P}

local instance bracketRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

theorem sectionHiggs_of_bracket (hd : BracketClosed B V (antiPlane P D))
    (hθ : ∀ T : Cover (dolbeaultJ P D).endomorphism (Model (B × V)),
      (realHiggs P θ).Integrable T) :
    ∃ (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)
        (h : (realHiggs P θ).Integrable C.toCover),
      ∀ (u : SmoothSection B V P.f) (hu : IsHiggsSection P u D θ),
        C.SectionHiggsStructure hC h u hu := by
  let _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  obtain ⟨T,hT⟩ := (DolbeaultModel.cover_iff P D).mp hd
  obtain ⟨C,hC⟩ := baseCover_exists T
  exact ⟨C,hC hT,(hθ T).changeCover C.toCover,C.sectionHiggs_structure (hC hT) _⟩

end NonlinearBKNMorphism.Graphs.BaseCover
