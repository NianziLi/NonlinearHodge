import NonlinearBKNMorphism.Geometry.Products.ProductParallelMoment
import NonlinearBKNMorphism.Geometry.Correspondence.StableAxes

/-! # Preservation of the split domain without any parallelism hypothesis -/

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

local instance localProductStableRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local notation "E" => B × V × W

local notation "R" => FiberProduct P Q
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IZ" => 𝓘(ℝ,B × W)
open NzLean.DifferentialGeometry.Definition216
open SmoothMorphism

set_option maxHeartbeats 1500000

open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Graphs.Hamiltonian

local notation "π₁" => «over» P.f Q.f
local notation "π₂" => forget P.f Q.f
local notation "U₀" => productBundle P Q
open FiberComoment
local notation "IR" => 𝓘(ℝ,B × V × W)

variable (m : FiberComoment B V P.f) (n : FiberComoment B W Q.f)

local notation "L" => fieldLeft P Q
local notation "K" => fieldRight P Q
local notation "M" => productComoment P Q m n

open VectorField GeometricData

variable (H : RealConnection B V P.f) (G : RealConnection B W Q.f)

local notation "AB" => productConnection P Q H G

theorem product_stable_domain
    (hp : StableDomain (P := P) H m) (hq : StableDomain (P := Q) G n) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    StableDomain (P := U₀) AB M := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  intro r a A hA t ht
  have hx : P.f t.val.1 ∈ (chartAt B r).source := ht
  have hz : Q.f t.val.2 ∈ (chartAt B r).source := t.property ▸ hx
  obtain ⟨l,k⟩ := productComoment_admissible P Q m n (A := A) hA
  have e := split_mlieBracket P Q m n (a := horizontalAxis H r a) (b := horizontalAxis G r a)
    (r := r) (fun x hx => horizontal_smooth (P := P) («K» := H) hx a)
    (fun z hz => horizontal_smooth (P := Q) («K» := G) hz a)
    (T := horizontalAxis AB r a) (A := A)
    (fun y hy => horizontal_smooth (P := U₀) («K» := AB) (x := y) hy a)
    (fun y _ => product_axis_left P Q H G r a y)
    (fun y _ => product_axis_right P Q H G r a y) hA
  exact (productComoment_related P Q m n t (hp r a _ l _ hx) (hq r a _ k _ hz)
    (T := mlieBracket IR (horizontalAxis AB r a) A)
    (fun y hy => (e y (hy.symm ▸ ht)).1) (fun y hy => (e y (hy.symm ▸ ht)).2)).1

end
end NonlinearBKNMorphism.Products