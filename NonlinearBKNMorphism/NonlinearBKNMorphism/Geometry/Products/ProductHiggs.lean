import NonlinearBKNMorphism.Geometry.Products.ComplexBundle
import NonlinearBKNMorphism.Geometry.Subfibrations.JointTangent
import NonlinearBKNMorphism.Geometry.Correspondence.HiggsTensorLift
import NonlinearBKNMorphism.Geometry.Correspondence.ConnectionFields

/-! # The almost Higgs field on a fiber product -/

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

local instance productHiggsRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B


local notation "R" => FiberProduct P Q
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IZ" => 𝓘(ℝ,B × W)
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open NonlinearBKNMorphism.Graphs.Hamiltonian

set_option maxHeartbeats 1500000


variable (A : HiggsTensor P) (D : HiggsTensor Q)

def productTensor :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    HiggsTensor (productBundle P Q) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  exact ⟨fun t => relativeTheta P Q t A D,fun t => relativeTheta_complex P Q t A D⟩

theorem productTensor_smooth (hA : A.Smooth) (hD : D.Smooth) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (productTensor P Q A D).Smooth := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  have h := product_smooth P Q
  intro x s hx b
  change P.f x.val.1 ∈ (chartAt B s).source at hx
  apply (ConnectionFields.section_iff _ _).mpr
  apply h.tangent_smooth_at
  · have ha := (ConnectionFields.section_iff _ _).mp (hA x.val.1 s hx b)
    apply (ha.comp x (h.left x)).congr_of_eventuallyEq
    filter_upwards with t
    let a := realD B B (chartAt B s).symm (chartAt B s (P.f t.val.1)) b
    apply congrArg (fun v : B × V => (⟨t.val.1,v⟩ : TangentBundle IX X))
    exact congrArg (fun z : verticalPair P Q t => z.1.val) (relativeTheta_val P Q t A D a)
  · have hd := (ConnectionFields.section_iff _ _).mp (hD x.val.2 s (x.property ▸ hx) b)
    apply (hd.comp x (h.right x)).congr_of_eventuallyEq
    filter_upwards with t
    let a (y : S) := realD B B (chartAt B s).symm (chartAt B s y) b
    apply congrArg (fun v : B × W => (⟨t.val.2,v⟩ : TangentBundle IZ Z))
    refine (congrArg (fun z : verticalPair P Q t => z.2.val)
      (relativeTheta_val P Q t A D (a (P.f t.val.1)))).trans ?_
    exact congrArg (fun y => (D.theta t.val.2 (a y)).val) t.property

variable (θ : AlmostHiggsField P) (η : AlmostHiggsField Q)

def productHiggs :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    AlmostHiggsField (productBundle P Q) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  exact (productTensor_smooth P Q _ _ (realHiggs_smooth P θ) (realHiggs_smooth Q η)).almostHiggs

theorem productHiggs_val (t : R) (b : B) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    relativeEquiv P Q t
      ((realHiggs (productBundle P Q) (productHiggs P Q θ η)).theta t b) =
        ((realHiggs P θ).theta t.val.1 b,(realHiggs Q η).theta t.val.2 b) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  exact relativeTheta_val P Q t (realHiggs P θ) (realHiggs Q η) b

end
end NonlinearBKNMorphism.Products
