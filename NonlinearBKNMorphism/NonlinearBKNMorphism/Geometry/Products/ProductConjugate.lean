import NonlinearBKNMorphism.Geometry.Products.ProductQuotient
import NonlinearBKNMorphism.Geometry.Products.ProductHiggs

/-!
# The conjugate field of the product

The antilinear part of the total lift can be read off without making
a new choice of a real form. Projecting to the two factors commutes
with this operation.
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

local instance productShiftRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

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

theorem product_anti (K : RealConnection B V P.f) (F : RealConnection B W Q.f)
    (t : R) (b : B) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    relativeEquiv P Q t ((realHorizontal T (productConnection P Q K F)).anti
        (Graphs.inducedJ T L) t b) =
      ((realHorizontal P K).anti (Graphs.inducedJ P H) t.val.1 b,
        (realHorizontal Q F).anti (Graphs.inducedJ Q G) t.val.2 b) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  let I := Graphs.inducedJ P H
  let J := Graphs.inducedJ Q G
  let A := productLift P Q t (realHorizontal P K) (realHorizontal Q F)
  have h : (Graphs.inducedJ T L).J t (A (Complex.I • b)) =
      (productJ P Q I J).J t (A (Complex.I • b)) :=
    (Graphs.inducedJ_unique T L (totalJ P Q I J) (totalJ_horizontal P Q H G) t _).symm
  have hp := projections_pseudo P Q I J
  apply Prod.ext
  · apply Subtype.ext
    change realD E (B × V) («over» P.f Q.f) t ((2 : ℝ)⁻¹ • (A b +
      (show E from (Graphs.inducedJ T L).J t (A (Complex.I • b))))) =
      (2 : ℝ)⁻¹ • ((show B × V from K.lift t.val.1 b) +
        (show B × V from I.J t.val.1 (K.lift t.val.1 (Complex.I • b))))
    have p : realD E (B × V) («over» P.f Q.f) t ((productJ P Q I J).J t (A (Complex.I • b))) =
        I.J t.val.1 (realD E (B × V) («over» P.f Q.f) t (A (Complex.I • b))) := hp.1 t _
    erw [map_smul,map_add,h,p]
    unfold A
    erw [lift_first,lift_first]
  · apply Subtype.ext
    change realD E (B × W) (forget P.f Q.f) t ((2 : ℝ)⁻¹ • (A b +
      (show E from (Graphs.inducedJ T L).J t (A (Complex.I • b))))) =
      (2 : ℝ)⁻¹ • ((show B × W from F.lift t.val.2 b) +
        (show B × W from J.J t.val.2 (F.lift t.val.2 (Complex.I • b))))
    have p : realD E (B × W) (forget P.f Q.f) t ((productJ P Q I J).J t (A (Complex.I • b))) =
        J.J t.val.2 (realD E (B × W) (forget P.f Q.f) t (A (Complex.I • b))) := hp.2 t _
    erw [map_smul,map_add,h,p]
    unfold A
    erw [lift_second,lift_second]

variable (θ : AlmostHiggsField P) (η : AlmostHiggsField Q)
  (φ : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
  (ψ : (z : Z) → antiSpace B →ₗ[ℂ] Q.T10 z)
  (hs : SmoothConjugateField P φ) (hr : SmoothConjugateField Q ψ)

local notation "K" => totalConnection P H θ φ hs
local notation "F" => totalConnection Q G η ψ hr
local notation "D" => productConnection P Q K F

def productConjugate :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (t : R) → antiSpace B →ₗ[ℂ] (T).T10 t := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  exact ConnectionFields.thetaBar T L D

local notation "Ψ" => productConjugate P Q H G θ η φ ψ hs hr

theorem productConjugate_smooth :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    SmoothConjugateField T Ψ := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  exact ConnectionFields.smooth_bar T L D

theorem productConjugate_val (t : R) (b : B) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    relativeEquiv P Q t (realVertical T t (Ψ t (baseBar b))) =
      (realVertical P t.val.1 (φ t.val.1 (baseBar b)),
        realVertical Q t.val.2 (ψ t.val.2 (baseBar b))) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  have h := shifted_anti T L (ConnectionFields.theta T L D)
    (ConnectionFields.thetaBar T L D) (ConnectionFields.smooth_bar T L D) t b
  unfold shiftedHorizontal at h
  rw [ConnectionFields.total T L D] at h
  exact (congrArg (relativeEquiv P Q t) h.symm).trans
    ((product_anti P Q H G K F t b).trans
      (Prod.ext (shifted_anti P H θ φ hs t.val.1 b) (shifted_anti Q G η ψ hr t.val.2 b)))

end
end NonlinearBKNMorphism.Products
