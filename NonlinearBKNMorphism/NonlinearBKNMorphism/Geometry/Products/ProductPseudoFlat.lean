import NonlinearBKNMorphism.Geometry.Products.ProductTotal
import NonlinearBKNMorphism.Geometry.Products.ProductCurvature
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianCurvatureTesting

/-!
# Intrinsic pseudocurvature of the product

A bundle map over the identity carrying the two lifts, the two Higgs
fields and the induced complex structures into one another carries
all the pseudocurvature components into one another. The two projections
of a fiber product jointly detect tangent vectors, hence pseudoflatness.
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

attribute [local instance] productComplexBaseSmooth
attribute [local instance low] chartsProdFiber smoothProdFiber

open NonlinearBKNMorphism.Sections
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.DolbeaultOperators

local instance productPseudoRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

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

open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Global
open VectorField
open NonlinearBKNMorphism.Subfibrations.Cartesian
  (Part component pseudoFlat_iff_parts vanishes higgs_axis_smooth higgsFamily axisFamily)

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IZ" => 𝓘(ℝ,B × W)
local notation "π₁" => «over» P.f Q.f
local notation "π₂" => forget P.f Q.f

variable (θ : AlmostHiggsField P) (η : AlmostHiggsField Q)
local notation "Θ" => productHiggs P Q θ η

/-- Naturality of the three pseudocurvature equations over the identity on the base. -/
theorem related_component {u : X → Z} (hu : ContMDiff IX IZ ∞ u)
    (he : ∀ x, P.f x = Q.f (u x))
    (hl : ∀ x a, realD (B × V) (B × W) u x (H.lift x a) = G.lift (u x) a)
    (hg : ∀ x a, realD (B × V) (B × W) u x ((realHiggs P θ).theta x a).val =
      ((realHiggs Q η).theta (u x) a).val)
    (hj : ∀ x v, realD (B × V) (B × W) u x ((Graphs.inducedJ P H).J x v) =
      (Graphs.inducedJ Q G).J (u x) (realD (B × V) (B × W) u x v))
    {x : X} {s : S} (hx : P.f x ∈ (chartAt B s).source) (k : Part) (a b : B) :
    realD (B × V) (B × W) u x (component P H θ k s a b x) =
      component Q G η k s a b (u x) := by
  let A := axisFamily Q G s
  let C := higgsFamily Q η s
  have hs : Q.f (u x) ∈ (chartAt B s).source := (he x) ▸ hx
  have eh (a : B) : ∀ᶠ y in 𝓝 x,
      Global.D (B × V) (B × W) u y (horizontalAxis H s a y) = A (u y) a := by
    filter_upwards with y
    refine (hl y (baseAxis s a (P.f y))).trans ?_
    rw [he]
    rfl
  have eg (a : B) : ∀ᶠ y in 𝓝 x,
      Global.D (B × V) (B × W) u y (higgsAxis θ s a y) = C (u y) a := by
    filter_upwards with y
    refine (hg y (baseAxis s a (P.f y))).trans ?_
    rw [he]
    rfl
  have hp (c : B) := horizontal_smooth (P := P) (K := H) hx c
  have hq (c : B) := horizontal_smooth (P := Q) (K := G) hs c
  have hθ (c : B) := higgs_axis_smooth P H θ hx c
  have hη (c : B) := higgs_axis_smooth Q G η hs c
  cases k with
  | real => exact related_curvature P Q H G hu he hl hx a b
  | dbar =>
    have e (v w : B) := related_curvature P Q H G hu he hl hx v w
    unfold component
    erw [map_add,map_sub,hj,map_add,e,e,e,e]
    rfl
  | mixed =>
    have e (v : B) : realD (B × V) (B × W) u x
        (mlieBracket IX (horizontalAxis H s v) (higgsAxis θ s b) x) =
        mlieBracket IZ (horizontalAxis G s v) (higgsAxis η s b) (u x) := by
      have h := pushed_bracket A C (U := horizontalAxis H s v) (V := higgsAxis θ s b)
        hu (hp v) (hθ b) hq hη (contMDiffAt_const (c := v))
        (contMDiffAt_const (c := b)) (eh v) (eg b)
      simp only [Global.D,mfderiv_const] at h
      change _ = C (u x) 0 - A (u x) 0 + _ at h
      rw [map_zero,map_zero,sub_zero,zero_add] at h
      exact h
    unfold component
    erw [map_add,hj,e,e]
    rfl
  | commute =>
    have h := pushed_bracket C C (U := higgsAxis θ s a) (V := higgsAxis θ s b)
      hu (hθ a) (hθ b) hη hη (contMDiffAt_const (c := a))
      (contMDiffAt_const (c := b)) (eg a) (eg b)
    simp only [Global.D,mfderiv_const] at h
    change _ = C (u x) 0 - C (u x) 0 + _ at h
    rw [sub_self,zero_add] at h
    exact h

/-- The product formula, both for the horizontal curvature and the three
components of the pseudocurvature. -/
theorem product_component {s : S} {t : R} (ht : P.f t.val.1 ∈ (chartAt B s).source)
    (k : Part) (a b : B) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (tangentEquiv P Q t (component T L Θ k s a b t)).val =
      (component P H θ k s a b t.val.1, component Q G η k s a b t.val.2) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  let I := Graphs.inducedJ P H
  let J := Graphs.inducedJ Q G
  have h (x : R) (v : E) :
      (Graphs.inducedJ T L).J x v = (productJ P Q I J).J x v :=
    (Graphs.inducedJ_unique T L (totalJ P Q I J) (totalJ_horizontal P Q H G) x _).symm
  have hp := projections_pseudo P Q I J
  erw [tangentEquiv_val P Q t]
  refine Prod.ext (related_component T P L H Θ θ (product_smooth P Q).left
    (fun _ => rfl) (lift_first P Q H G) ?_ ?_ (x := t) ht k a b)
    (related_component T Q L G Θ η (product_smooth P Q).right
    (fun u => u.property) (lift_second P Q H G) ?_ ?_ (x := t) ht k a b)
  · exact fun x v => congrArg (fun y : verticalPair P Q x => y.1.val)
      (productHiggs_val P Q θ η x v)
  · intro x v
    erw [h]
    exact hp.1 x v
  · exact fun x v => congrArg (fun y : verticalPair P Q x => y.2.val)
      (productHiggs_val P Q θ η x v)
  · intro x v
    erw [h]
    exact hp.2 x v

theorem product_vanishes (k : Part) (hp : vanishes P H θ k) (hq : vanishes Q G η k) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    vanishes T L Θ k := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  intro s t ht a b
  have h₁ : P.f t.val.1 ∈ (chartAt B s).source := ht
  have h₂ : Q.f t.val.2 ∈ (chartAt B s).source := t.property ▸ h₁
  apply (tangentEquiv P Q t).injective
  apply Subtype.ext
  erw [product_component P Q H G θ η h₁ k a b,hp s _ h₁,hq s _ h₂,map_zero]
  rfl

theorem product_pseudoFlat (hp : PseudoFlat H θ) (hq : PseudoFlat G η) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    PseudoFlat L Θ := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  obtain ⟨h₁,h₂,h₃⟩ := (pseudoFlat_iff_parts P H θ).mp hp
  obtain ⟨k₁,k₂,k₃⟩ := (pseudoFlat_iff_parts Q G η).mp hq
  exact (pseudoFlat_iff_parts T L Θ).mpr
    ⟨product_vanishes P Q H G θ η .dbar h₁ k₁,
      product_vanishes P Q H G θ η .mixed h₂ k₂,
      product_vanishes P Q H G θ η .commute h₃ k₃⟩

end
end NonlinearBKNMorphism.Products
