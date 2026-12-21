import NonlinearBKNMorphism.Geometry.Products.ProductConjugate
import NonlinearBKNMorphism.Geometry.Products.ProductComoment
import NonlinearBKNMorphism.Geometry.Correspondence.FiberAdapted

/-! # The product real generators lie in the split comoment domain -/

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

local instance productDomainRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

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

open Coupling.Global FiberComoment

local notation "Ψ" => productConjugate P Q H G θ η φ ψ hs hr
local notation "Θ" => productHiggs P Q θ η
local notation "π₁" => «over» P.f Q.f
local notation "π₂" => forget P.f Q.f

theorem realField_eq (x : X) (b : B) :
    (show B × V from realField θ φ b x) = (2 : ℝ)⁻¹ •
      ((show B × V from ((realHiggs P θ).theta x b).val) +
        -(show B × V from (realVertical P x (φ x (baseBar b))).val)) := by
  have e := real_shift_difference (θ := θ) (θbar := φ) x b
  have d := congrArg (fun w : B × V => (2 : ℝ)⁻¹ • w) e
  change (2 : ℝ)⁻¹ • _ = (2 : ℝ)⁻¹ • (2 : ℝ) • (show B × V from realField θ φ b x) at d
  rw [inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] at d
  exact d.symm

theorem product_realField (t : R) (b : B) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    D E (B × V) π₁ t (realField Θ Ψ b t) = realField θ φ b t.val.1 ∧
      D E (B × W) π₂ t (realField Θ Ψ b t) = realField η ψ b t.val.2 := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  have h := productHiggs_val P Q θ η t b
  have k := productConjugate_val P Q H G θ η φ ψ hs hr t b
  have v := realField_eq T Θ Ψ t b
  constructor
  · have a : D E (B × V) π₁ t ((realHiggs T Θ).theta t b).val =
        ((realHiggs P θ).theta t.val.1 b).val :=
      congrArg (fun y : verticalPair P Q t => y.1.val) h
    have c : D E (B × V) π₁ t (realVertical T t (Ψ t (baseBar b))).val =
        (realVertical P t.val.1 (φ t.val.1 (baseBar b))).val :=
      congrArg (fun y : verticalPair P Q t => y.1.val) k
    refine (congrArg (D E (B × V) π₁ t) v).trans (Eq.trans ?_
      (realField_eq P θ φ t.val.1 b).symm)
    erw [map_smul,map_add,map_neg,a,c]
  · have a : D E (B × W) π₂ t ((realHiggs T Θ).theta t b).val =
        ((realHiggs Q η).theta t.val.2 b).val :=
      congrArg (fun y : verticalPair P Q t => y.2.val) h
    have c : D E (B × W) π₂ t (realVertical T t (Ψ t (baseBar b))).val =
        (realVertical Q t.val.2 (ψ t.val.2 (baseBar b))).val :=
      congrArg (fun y : verticalPair P Q t => y.2.val) k
    refine (congrArg (D E (B × W) π₂ t) v).trans (Eq.trans ?_
      (realField_eq Q η ψ t.val.2 b).symm)
    erw [map_smul,map_add,map_neg,a,c]

variable (m : FiberComoment B V P.f) (n : FiberComoment B W Q.f)

theorem product_fiberDomain (hp : FiberDomain θ φ m) (hq : FiberDomain η ψ n) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    FiberDomain Θ Ψ (productComoment P Q m n) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  intro s b
  have e := fun t => product_realField P Q H G θ η φ ψ hs hr t b
  exact ⟨(fieldLeft P Q).mem_of_related m (A := realField Θ Ψ b) (C := realField θ φ b)
      (fun t _ => (e t).1) (hp s b),
    (fieldRight P Q).mem_of_related n (A := realField Θ Ψ b) (C := realField η ψ b)
      (fun t _ => (e t).2) (hq s b)⟩

end
end NonlinearBKNMorphism.Products
