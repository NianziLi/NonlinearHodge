import NonlinearBKNMorphism.Geometry.Products.ProductEquivariant
import NonlinearBKNMorphism.Geometry.Products.ProductConnection

/-! # Preservation of the split Lie algebra and parallelism of its comoment -/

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

local instance localProductParallelRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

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
  (g : FiberwiseKahlerMetric P) (h : FiberwiseKahlerMetric Q)

local notation "AB" => productConnection P Q H G

theorem product_axis_left (r : S) (a : B) (t : R) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    D E (B × V) π₁ t (horizontalAxis AB r a t) = horizontalAxis H r a t.val.1 :=
  lift_first P Q H G t (baseAxis r a (P.f t.val.1))

theorem product_axis_right (r : S) (a : B) (t : R) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    D E (B × W) π₂ t (horizontalAxis AB r a t) = horizontalAxis G r a t.val.2 := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  refine (lift_second P Q H G t (baseAxis r a (P.f t.val.1))).trans ?_
  rw [t.property]
  rfl

theorem product_parallel_fiber (hg : RelativeLaw g m) (hh : RelativeLaw h n)
    (hp : m.Parallel H) (hq : n.Parallel G) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (M).Parallel AB := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  intro r a A hA t ht
  have hx : P.f t.val.1 ∈ (chartAt B r).source := ht
  have hz : Q.f t.val.2 ∈ (chartAt B r).source := t.property ▸ hx
  obtain ⟨l,k⟩ := productComoment_admissible P Q m n (A := A) hA
  obtain ⟨hu,eu⟩ := hp r a _ l _ hx
  obtain ⟨hv,ev⟩ := hq r a _ k _ hz
  have e := split_mlieBracket P Q m n (a := horizontalAxis H r a) (b := horizontalAxis G r a)
    (r := r) (fun x hx => horizontal_smooth (P := P) («K» := H) hx a)
    (fun z hz => horizontal_smooth (P := Q) («K» := G) hz a)
    (T := horizontalAxis AB r a) (A := A)
    (fun y hy => horizontal_smooth (P := U₀) («K» := AB) (x := y) hy a)
    (fun y _ => product_axis_left P Q H G r a y)
    (fun y _ => product_axis_right P Q H G r a y) hA
  obtain ⟨h₁,e₁⟩ := productComoment_related P Q m n t hu hv
    (T := mlieBracket IR (horizontalAxis AB r a) A)
    (fun y hy => (e y (hy.symm ▸ ht)).1) (fun y hy => (e y (hy.symm ▸ ht)).2)
  refine ⟨h₁,?_⟩
  have d := (productComoment_deriv P Q m n t ht hA
    (hg r _ l _ hx).1 (hh r _ k _ hz).1).2 (horizontalAxis AB r a t)
  erw [product_axis_left,product_axis_right,eu,ev] at d
  exact d.trans e₁.symm

end
end NonlinearBKNMorphism.Products