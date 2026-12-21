import NonlinearBKNMorphism.Geometry.Products.ProductMomentLaws
import NonlinearBKNMorphism.Geometry.Products.ProductCurvature
import NonlinearBKNMorphism.Geometry.Products.ProductPreservation

/-! # Product curvature domain and sum of the two base corrections -/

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

local instance localProductCorrectionRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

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
    (hm : CurvatureInDomain (P := P) H m) (hn : CurvatureInDomain (P := Q) G n)

local notation "AB" => productConnection P Q H G

include hm hn in
theorem product_curvature_domain :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    CurvatureInDomain (P := U₀) AB M := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  intro s a b
  have e (t : R) (ht : projection P Q t = s) :=
    product_curvatureAxis P Q H G (s := s) (t := t)
      (show P.f t.val.1 ∈ (chartAt B s).source from by
        change projection P Q t ∈ _
        rw [ht]
        exact mem_chart_source B s) a b
  exact ⟨(L).mem_of_related m (A := curvatureAxis AB s a b) (C := curvatureAxis H s a b)
      (fun t ht => congrArg Prod.fst (e t ht)) (hm s a b),
    (K).mem_of_related n (A := curvatureAxis AB s a b) (C := curvatureAxis G s a b)
      (fun t ht => congrArg Prod.snd (e t ht)) (hn s a b)⟩

include hm hn in
theorem product_curvature_value (t : R) (a b : B) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (M).value (curvatureAxis AB (projection P Q t) a b) t =
      m.value (curvatureAxis H (P.f t.val.1) a b) t.val.1 +
      n.value (curvatureAxis G (Q.f t.val.2) a b) t.val.2 := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  have e (y : R) (hy : projection P Q y = projection P Q t) :=
    product_curvatureAxis P Q H G (s := projection P Q t) (t := y)
      (show P.f y.val.1 ∈ (chartAt B (projection P Q t)).source from by
        change projection P Q y ∈ _
        rw [hy]
        exact mem_chart_source B (projection P Q t)) a b
  refine (productComoment_related P Q m n t (hm _ a b) (hn _ a b)
    (T := curvatureAxis AB (projection P Q t) a b)
    (fun y hy => congrArg Prod.fst (e y hy)) (fun y hy => ?_)).2
  rw [← t.property]
  exact congrArg Prod.snd (e y hy)

variable {Ω : Subfibrations.TwoForm (B × V) X} {η : Subfibrations.TwoForm (B × W) Z}
  {ζ ξ : Subfibrations.TwoForm B S}

theorem product_horizontal_two (t : R) (a b : B) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    productTwo P Q Ω η t ![(AB).lift t a,(AB).lift t b] =
      Ω t.val.1 ![H.lift t.val.1 a,H.lift t.val.1 b] +
      η t.val.2 ![G.lift t.val.2 a,G.lift t.val.2 b] := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  exact (productTwo_apply P Q (Ω := Ω) (η := η) t ((AB).lift t a) ((AB).lift t b)).trans
    (productForm_horizontal P Q t _ _ (realHorizontal P H) (realHorizontal Q G) a b)

include hm hn in
theorem product_baseCorrection (ha : BaseCorrection (P := P) H m Ω ζ)
    (hb : BaseCorrection (P := Q) G n η ξ) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    BaseCorrection (P := U₀) AB M (productTwo P Q Ω η) (ζ + ξ) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  intro t a b
  refine (congrArg₂ (· + ·) (product_horizontal_two P Q H G (Ω := Ω) (η := η) t a b)
    (product_curvature_value P Q m n H G hm hn t a b)).trans ?_
  rw [add_add_add_comm,ha,hb,← t.property]
  rfl

end
end NonlinearBKNMorphism.Products