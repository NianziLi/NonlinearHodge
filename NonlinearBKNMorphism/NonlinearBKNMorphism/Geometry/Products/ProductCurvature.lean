import NonlinearBKNMorphism.Geometry.Products.ProductConnection
import NonlinearBKNMorphism.Geometry.Subfibrations.PushedBracket
import NonlinearBKNMorphism.Geometry.Coupling.ClosedCurvature
import NonlinearBKNMorphism.Geometry.Graphs.InducedAtlas

/-! # Curvature and flatness of the product connection -/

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

local instance productCurvatureRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local notation "E" => B × V × W


local notation "R" => FiberProduct P Q
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IZ" => 𝓘(ℝ,B × W)
open NzLean.DifferentialGeometry.Definition216
open SmoothMorphism

set_option maxHeartbeats 1500000


variable (H : RealConnection B V P.f) (G : RealConnection B W Q.f)


open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Graphs.Hamiltonian

local notation "π₁" => «over» P.f Q.f
local notation "π₂" => forget P.f Q.f
local notation "U₀" => productBundle P Q
local notation "A" => productConnection P Q H G

open ComplexFiberBundle.Geometry.ComplexBundles VectorField

/-- Smooth maps over the identity taking one horizontal lift to another
also carry the curvature on base chart axes to the corresponding curvature. -/
theorem related_curvature {u : X → Z} (hu : ContMDiff IX IZ ∞ u)
    (he : ∀ x, P.f x = Q.f (u x))
    (hl : ∀ x a, realD (B × V) (B × W) u x (H.lift x a) = G.lift (u x) a)
    {x : X} {s : S} (hx : P.f x ∈ (chartAt B s).source) (a b : B) :
    realD (B × V) (B × W) u x (curvatureAxis H s a b x) =
      curvatureAxis G s a b (u x) := by
  let T (z : Z) : B →ₗ[ℝ] TangentSpace IZ z :=
    (G.lift z).comp (realD B B (chartAt B s).symm (chartAt B s (Q.f z))).toLinearMap
  have hs : Q.f (u x) ∈ (chartAt B s).source := (he x) ▸ hx
  have eq (a : B) : ∀ᶠ y in 𝓝 x,
      Global.D (B × V) (B × W) u y (horizontalAxis H s a y) = T (u y) a := by
    filter_upwards with y
    refine (hl y (baseAxis s a (P.f y))).trans ?_
    rw [he]
    rfl
  have hs₁ (c : B) := horizontal_smooth (P := P) (K := H) hx c
  have hs₂ (c : B) := horizontal_smooth (P := Q) (K := G) hs c
  have e := pushed_bracket T T (U := horizontalAxis H s a) (V := horizontalAxis H s b)
    hu (hs₁ a) (hs₁ b) hs₂ hs₂ (contMDiffAt_const (c := a))
    (contMDiffAt_const (c := b)) (eq a) (eq b)
  simp only [Global.D,mfderiv_const] at e
  change _ = T (u x) 0 - T (u x) 0 + _ at e
  rw [sub_self,zero_add] at e
  exact e

/-- Both components of the curvature in the embedded tangent space. -/
theorem product_curvatureAxis {s : S} {t : R} (ht : P.f t.val.1 ∈ (chartAt B s).source)
    (a b : B) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (realD E (B × V) π₁ t (curvatureAxis A s a b t),
      realD E (B × W) π₂ t (curvatureAxis A s a b t)) =
      (curvatureAxis H s a b t.val.1, curvatureAxis G s a b t.val.2) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  exact Prod.ext (related_curvature U₀ P A H (product_smooth P Q).left
      (fun _ => rfl) (lift_first P Q H G) (x := t) ht a b)
    (related_curvature U₀ Q A G (product_smooth P Q).right
      (fun u => u.property) (lift_second P Q H G) (x := t) ht a b)

theorem product_flat (h : FlatConnection (P := P) H) (k : FlatConnection (P := Q) G) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    FlatConnection (P := U₀) A := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  intro s t ht a b
  have h₁ : P.f t.val.1 ∈ (chartAt B s).source := ht
  have h₂ : Q.f t.val.2 ∈ (chartAt B s).source := t.property ▸ h₁
  apply (product_smooth P Q).injection t
  refine (product_curvatureAxis P Q H G (t := t) h₁ a b).trans ?_
  exact Prod.ext ((h _ _ h₁ a b).trans (map_zero _).symm)
    ((k _ _ h₂ a b).trans (map_zero _).symm)

end
end NonlinearBKNMorphism.Products