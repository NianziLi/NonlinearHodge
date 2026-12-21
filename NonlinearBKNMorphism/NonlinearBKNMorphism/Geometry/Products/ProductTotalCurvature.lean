import NonlinearBKNMorphism.Geometry.Products.ProductCurvature
import NonlinearBKNMorphism.Geometry.Products.ProductTotal

/-! # Curvature of the sum of the connection and the two Higgs terms -/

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

local instance productTotalCurvatureRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local notation "E" => B × V × W

local notation "R" => FiberProduct P Q
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open NonlinearBKNMorphism.Graphs.Hamiltonian

set_option maxHeartbeats 1500000

open SmoothMorphism Coupling.Global VectorField

variable (H : RealConnection B V P.f) (G : RealConnection B W Q.f)

local notation "T" => productBundle P Q
local notation "L" => productConnection P Q H G

variable (θ : AlmostHiggsField P) (η : AlmostHiggsField Q)
  (φ : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
  (ψ : (z : Z) → antiSpace B →ₗ[ℂ] Q.T10 z)
  (hs : SmoothConjugateField P φ) (hr : SmoothConjugateField Q ψ)

local notation "K" => totalConnection P H θ φ hs
local notation "F" => totalConnection Q G η ψ hr

local notation "Ψ" => productConjugate P Q H G θ η φ ψ hs hr
local notation "Θ" => productHiggs P Q θ η


local notation "AB" => totalConnection T L Θ Ψ (productConjugate_smooth P Q H G θ η φ ψ hs hr)
local notation "π₁" => «over» P.f Q.f
local notation "π₂" => forget P.f Q.f

theorem product_total_curvature {s : S} {t : R}
    (ht : P.f t.val.1 ∈ (chartAt B s).source) (a b : B) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (realD E (B × V) π₁ t (curvatureAxis AB s a b t),
      realD E (B × W) π₂ t (curvatureAxis AB s a b t)) =
      (curvatureAxis K s a b t.val.1, curvatureAxis F s a b t.val.2) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  rw [product_totalConnection]
  exact product_curvatureAxis P Q K F (t := t) ht a b

theorem product_total_flat (hp : FlatConnection (P := P) K) (hq : FlatConnection (P := Q) F) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    FlatConnection (P := T) AB := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  rw [product_totalConnection]
  exact product_flat P Q K F hp hq

end
end NonlinearBKNMorphism.Products
