import NonlinearBKNMorphism.Geometry.Products.ComplexBundle
import NonlinearBKNMorphism.Geometry.Subfibrations.JointTangent
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianConnection

/-! # A smooth connection on the fiber product -/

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

local instance productConnectionRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local notation "E" => B × V × W


local notation "R" => FiberProduct P Q
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IZ" => 𝓘(ℝ,B × W)
open NzLean.DifferentialGeometry.Definition216
open SmoothMorphism

set_option maxHeartbeats 1500000


variable (H : RealConnection B V P.f) (G : RealConnection B W Q.f)

local notation "L" => realHorizontal P H
local notation "K" => realHorizontal Q G
local notation "TX" => TangentBundle IX X
local notation "TZ" => TangentBundle IZ Z

theorem lift_first (t : R) (b : B) :
    letI := fiberAtlas (smoothPair P Q)
    realD E (B × V) («over» P.f Q.f) t (productLift P Q t L K b) = H.lift t.val.1 b :=
  congrArg (fun a : fiberTangent P Q t => a.val.1) (productLift_val P Q t L K b)

theorem lift_second (t : R) (b : B) :
    letI := fiberAtlas (smoothPair P Q)
    realD E (B × W) (forget P.f Q.f) t (productLift P Q t L K b) = G.lift t.val.2 b :=
  congrArg (fun a : fiberTangent P Q t => a.val.2) (productLift_val P Q t L K b)

def productConnection :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    RealConnection B (V × W) (projection P Q) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  have h := product_smooth P Q
  let l (t : R) := productLift P Q t L K
  refine ⟨smooth_product_projection P Q,l,fun t => productLift_base P Q t L K,?_⟩
  intro t
  apply h.tangent_smooth_at
  · apply ((H.smooth.comp (h.left.contMDiff_tangentMap (m := ∞) (by simp))) t).congr_of_eventuallyEq
    filter_upwards with u
    apply congrArg (fun v : B × V => (⟨u.1.val.1,v⟩ : TX))
    change realD E (B × V) («over» P.f Q.f) u.1 ((show E from u.2) - l u.1
      (realD E B (projection P Q) u.1 u.2)) =
        realD E (B × V) («over» P.f Q.f) u.1 u.2 - (show B × V from H.lift u.1.val.1
          (realD (B × V) B P.f u.1.val.1 (realD E (B × V) («over» P.f Q.f) u.1 u.2)))
    unfold l
    rw [map_sub,lift_first]
    apply congrArg (fun b => realD E (B × V) («over» P.f Q.f) u.1 u.2 -
      (show B × V from H.lift u.1.val.1 b))
    exact (tangent_base P Q u.1 u.2).symm
  · apply ((G.smooth.comp (h.right.contMDiff_tangentMap (m := ∞) (by simp))) t).congr_of_eventuallyEq
    filter_upwards with u
    apply congrArg (fun v : B × W => (⟨u.1.val.2,v⟩ : TZ))
    change realD E (B × W) (forget P.f Q.f) u.1 ((show E from u.2) - l u.1
      (realD E B (projection P Q) u.1 u.2)) =
        realD E (B × W) (forget P.f Q.f) u.1 u.2 - (show B × W from G.lift u.1.val.2
          (realD (B × W) B Q.f u.1.val.2 (realD E (B × W) (forget P.f Q.f) u.1 u.2)))
    unfold l
    rw [map_sub,lift_second]
    apply congrArg (fun b => realD E (B × W) (forget P.f Q.f) u.1 u.2 -
      (show B × W from G.lift u.1.val.2 b))
    exact (tangent_base P Q u.1 u.2).symm.trans (h.compatible P.smooth Q.smooth u.1 u.2)

end
end NonlinearBKNMorphism.Products
