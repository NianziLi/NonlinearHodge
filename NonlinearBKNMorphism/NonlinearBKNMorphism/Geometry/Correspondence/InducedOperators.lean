import NonlinearBKNMorphism.Geometry.Correspondence.TangentOperators
import NonlinearBKNMorphism.Geometry.Correspondence.OperatorOfAtlas
import NonlinearBKNMorphism.Geometry.Graphs.InducedAdapted

/-!
# Integrability of the induced operators

The ambient bracket test supplies a complex atlas. Projecting that atlas
along the immersion gives the scalar bracket test on the source as well
as both nonlinear Higgs equations. The equations then hold in every
compatible atlas. No complex vector space structure on either real fiber
model occurs in the statement.
-/

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs
open ComplexCoordinates

set_option maxHeartbeats 800000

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
  {I : TotalJ P} {K : TotalJ Q}

open ComplexFiberBundle.Geometry.DolbeaultOperators
open Linearization.Curved Sections

namespace SmoothMorphism

local instance inducedRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

variable (F : SmoothMorphism P Q) (D : QuotientDbar Q) (φ : AlmostHiggsField Q)

theorem operators_integrable (hi : F.FiberImmersion)
    (hD : BracketClosed B W (antiPlane Q D))
    (hφ : ∀ T : Cover (dolbeaultJ Q D).endomorphism (Model (B × W)),
      (realHiggs Q φ).Integrable T)
    {d : QuotientDbar P} {θ : AlmostHiggsField P}
    (hm : F.IsHiggs (dolbeaultJ P d) (dolbeaultJ Q D) (realHiggs P θ) (realHiggs Q φ)) :
    BracketClosed B V (antiPlane P d) ∧
      ∀ C : Cover (dolbeaultJ P d).endomorphism (Model (B × V)),
        (realHiggs P θ).Integrable C := by
  obtain ⟨T,hT⟩ := (DolbeaultModel.cover_iff Q D).mp hD
  obtain ⟨A⟩ := F.induced_atlas _ _ T hi hm.1
  have hA := A.smooth hT F.smooth
  have hθ := F.induced_integrable _ _ _ _ A hm (hφ T)
  exact ⟨(DolbeaultModel.cover_iff P d).mpr ⟨A.toCover,hA⟩,fun C => hθ.changeCover C⟩

theorem higgsTangent_iff_integrable_operators (I : TotalJ P)
    (hi : F.FiberImmersion) (hf : F.FiberwiseHolomorphic)
    (hD : BracketClosed B W (antiPlane Q D))
    (hφ : ∀ T : Cover (dolbeaultJ Q D).endomorphism (Model (B × W)),
      (realHiggs Q φ).Integrable T) :
    F.HiggsTangent I (dolbeaultJ Q D) (realHiggs Q φ) ↔
      ∃! data : QuotientDbar P × AlmostHiggsField P,
        F.IsHiggs (dolbeaultJ P data.1) (dolbeaultJ Q D)
          (realHiggs P data.2) (realHiggs Q φ) ∧
        BracketClosed B V (antiPlane P data.1) ∧
        ∀ C : Cover (dolbeaultJ P data.1).endomorphism (Model (B × V)),
          (realHiggs P data.2).Integrable C := by
  rw [F.higgsTangent_iff_operators I D φ hi hf]
  constructor
  · rintro ⟨a,h,u⟩
    exact ⟨a,⟨h,F.operators_integrable D φ hi hD hφ h⟩,fun b hb => u b hb.1⟩
  · rintro ⟨a,⟨h,_⟩,u⟩
    exact ⟨a,h,fun b hb => u b ⟨hb,F.operators_integrable D φ hi hD hφ hb⟩⟩

end SmoothMorphism
end NonlinearBKNMorphism.Graphs
