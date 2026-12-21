import NonlinearBKNMorphism.Geometry.Products.ProductConjugate

/-! # Compatibility of the total connection with fiber products -/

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

local instance productTotalRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local notation "E" => B × V × W


local notation "R" => FiberProduct P Q
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open NonlinearBKNMorphism.Graphs.Hamiltonian

set_option maxHeartbeats 1500000


open SmoothMorphism

variable (H : RealConnection B V P.f) (G : RealConnection B W Q.f)

local notation "T" => productBundle P Q
local notation "L" => productConnection P Q H G

variable (θ : AlmostHiggsField P) (η : AlmostHiggsField Q)
  (φ : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
  (ψ : (z : Z) → antiSpace B →ₗ[ℂ] Q.T10 z)
  (hs : SmoothConjugateField P φ) (hr : SmoothConjugateField Q ψ)

local notation "K" => totalConnection P H θ φ hs
local notation "F" => totalConnection Q G η ψ hr
local notation "D" => productConnection P Q K F


local notation "Ψ" => productConjugate P Q H G θ η φ ψ hs hr
local notation "Θ" => productHiggs P Q θ η

theorem product_totalConnection :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    totalConnection T L Θ Ψ (productConjugate_smooth P Q H G θ η φ ψ hs hr) = D := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  have eq_conn {U W : RealConnection B (V × W) (projection P Q)}
      (h : ∀ t b, U.lift t b = W.lift t b) : U = W := by
    have e : U.lift = W.lift := funext fun t => LinearMap.ext (h t)
    cases U
    cases W
    cases e
    rfl
  apply eq_conn
  intro t b
  apply (tangentEquiv P Q t).injective
  apply Subtype.ext
  let a := (realHiggs T Θ).theta t b
  let c := realVertical T t (Ψ t (baseBar b))
  have h := productHiggs_val P Q θ η t b
  have hc := productConjugate_val P Q H G θ η φ ψ hs hr t b
  apply Prod.ext
  · let π := realD E (B × V) («over» P.f Q.f) t
    change π (productLift P Q t (realHorizontal P H) (realHorizontal Q G) b +
        ((show E from a.val) + (show E from c.val))) =
      π (productLift P Q t (realHorizontal P K) (realHorizontal Q F) b)
    have ha : π a.val = ((realHiggs P θ).theta t.val.1 b).val :=
      congrArg (fun y : verticalPair P Q t => y.1.val) h
    have hd : π c.val = (realVertical P t.val.1 (φ t.val.1 (baseBar b))).val :=
      congrArg (fun y : verticalPair P Q t => y.1.val) hc
    rw [map_add,map_add,ha,hd]
    unfold π
    rw [lift_first,lift_first]
    rfl
  · let π := realD E (B × W) (forget P.f Q.f) t
    change π (productLift P Q t (realHorizontal P H) (realHorizontal Q G) b +
        ((show E from a.val) + (show E from c.val))) =
      π (productLift P Q t (realHorizontal P K) (realHorizontal Q F) b)
    have ha : π a.val = ((realHiggs Q η).theta t.val.2 b).val :=
      congrArg (fun y : verticalPair P Q t => y.2.val) h
    have hd : π c.val = (realVertical Q t.val.2 (ψ t.val.2 (baseBar b))).val :=
      congrArg (fun y : verticalPair P Q t => y.2.val) hc
    rw [map_add,map_add,ha,hd]
    unfold π
    rw [lift_second,lift_second]
    rfl

end
end NonlinearBKNMorphism.Products
