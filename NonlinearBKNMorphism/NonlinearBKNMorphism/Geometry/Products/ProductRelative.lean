import NonlinearBKNMorphism.Geometry.Products.JointRelative
import NonlinearBKNMorphism.Geometry.Products.ProductHiggs
import NonlinearBKNMorphism.Geometry.Products.ProductQuotient
import NonlinearBKNMorphism.Geometry.Linearization.RelativeEquivalence

/-!
# Relative holomorphicity of the product Higgs field

Both projections are Higgs morphisms and their vertical derivatives
identify the vertical space with the product of the two factors.
-/

open scoped Manifold ContDiff Topology
open Filter
open NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Graphs

namespace NonlinearBKNMorphism.Products

noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℝ W]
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
  (P : ComplexFiberBundleOver B V X S Y)
  (Q : ComplexFiberBundleOver B W Z S U)


attribute [local instance] chartsProdFiber smoothProdFiber productComplexBaseSmooth

open NonlinearBKNMorphism.Sections
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.DolbeaultOperators

local instance relativeRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B



local notation "R" => FiberProduct P Q
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open NonlinearBKNMorphism.Graphs.Hamiltonian

set_option maxHeartbeats 1500000


open Linearization.Curved

local notation "T" => productBundle P Q

def projLeft :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    SmoothMorphism T P := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  exact ⟨«over» P.f Q.f,(product_smooth P Q).left,rfl⟩

def projRight :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    SmoothMorphism T Q := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  exact ⟨forget P.f Q.f,(product_smooth P Q).right,funext fun t => t.property.symm⟩

variable (I : TotalJ P) (J : TotalJ Q) (θ : AlmostHiggsField P) (η : AlmostHiggsField Q)
local notation "Θ" => realHiggs T (productHiggs P Q θ η)

theorem projections_higgs :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (projLeft P Q).IsHiggs (totalJ P Q I J) I Θ (realHiggs P θ) ∧
    (projRight P Q).IsHiggs (totalJ P Q I J) J Θ (realHiggs Q η) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  have h := projections_pseudo P Q I J
  exact ⟨⟨h.1,fun t b => congrArg Prod.fst (productHiggs_val P Q θ η t b)⟩,
    ⟨h.2,fun t b => congrArg Prod.snd (productHiggs_val P Q θ η t b)⟩⟩

theorem productHiggs_relative [PreconnectedSpace Y] [PreconnectedSpace U]
    (H : RealConnection B V P.f) (G : RealConnection B W Q.f)
    (hθ : RelativeField θ) (hη : RelativeField η) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    RelativeField (productHiggs P Q θ η) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  have h := projections_higgs P Q (Graphs.inducedJ P H) (Graphs.inducedJ Q G) θ η
  apply (relativeField_iff (P := T) (productConnection P Q H G)).mpr
  refine SmoothMorphism.joint_relative (projLeft P Q) (projRight P Q)
    ?_ ?_ ?_ h.1 h.2 hθ.real_relative hη.real_relative
  · exact fun t => (relativeEquiv P Q t).injective
  · exact (projLeft P Q).fiberwise_of_pseudoholomorphic _ _ h.1.1
  · exact (projRight P Q).fiberwise_of_pseudoholomorphic _ _ h.2.1

end
end NonlinearBKNMorphism.Products
