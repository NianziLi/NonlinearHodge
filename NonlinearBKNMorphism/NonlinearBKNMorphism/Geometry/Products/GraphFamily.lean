import NonlinearBKNMorphism.Geometry.Correspondence.IntegrableAtlas
import NonlinearBKNMorphism.Geometry.Products.GraphFrame
import NonlinearBKNMorphism.Geometry.Products.GraphAxes

/-!
# Graphs as immersed families

On the first factor choose any smooth complex atlas inducing the
prescribed complex structure. In those charts the graph is a family
immersed in the product exactly when the second component is
holomorphic along the fibers.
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

local instance graphFamilyRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local notation "E" => B × V × W

local notation "R" => FiberProduct P Q
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open NonlinearBKNMorphism.Graphs.Hamiltonian

set_option maxHeartbeats 1500000


variable (I : TotalJ P) (K : TotalJ Q) (g : SmoothMorphism P Q)
local notation "T" => productBundle P Q
local notation "A" => B × V
local notation "M" => Model (B × V)

variable (C : Cover I.endomorphism (Model (B × V)))

def graphProjection (x : X) : M →ₗ[ℂ] B := by
  let L := (realD A B P.f x).toLinearMap.comp (C.realFrame x).toLinearMap
  have h (v : M) : L (Complex.I • v) = Complex.I • L v := by
    change realD A B P.f x (C.realFrame x (Complex.I • v)) = _
    rw [C.realFrame_I]
    exact I.base x _
  exact
    { toFun := L
      map_add' := map_add L
      map_smul' := fun a b => by
        change L (a • b) = a • L b
        rw [← Complex.re_add_im a]
        simp only [add_smul,mul_smul,Complex.coe_smul,map_add,map_smul,h] }

theorem graphProjection_onto (x : X) : Function.Surjective (graphProjection P I C x) :=
  (Cartesian.submersion P x).comp (C.realFrame x).surjective

theorem graphFamily_iff (hc : C.Smooth) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    letI := C.charts
    (∃ L : ImmersedFamily (totalJ P Q I K) M X, L.u = g.graphMap) ↔
      g.FiberwiseHolomorphic := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  let _ := C.charts
  have e (x : X) (v : M) :
      graphProjection P I C x v = realD M B P.f x v :=
    (C.rechart_realD hc P.smooth x v).symm
  have h (x : X) (v : M) : realD M E g.graphMap x v =
      realD A E g.graphMap x (C.realFrame x v) :=
    C.rechart_realD hc (smooth_graph P Q g) x v
  rw [← graph_vertical_iff P Q I K g]
  constructor
  · rintro ⟨L,hL⟩ x v
    let a := (C.realFrame x).symm v.val
    have ha : C.realFrame x a = v.val := (C.realFrame x).apply_symm_apply _
    have hp : L.π x a = 0 := by
      rw [L.projection,hL]
      change realD M B P.f x a = 0
      rw [← e]
      change realD A B P.f x (C.realFrame x a) = 0
      rw [ha]
      exact v.property
    have hj := L.hol x a hp
    rw [hL] at hj
    change realD M E g.graphMap x (Complex.I • a) =
      (totalJ P Q I K).J (g.graphMap x) (realD M E g.graphMap x a) at hj
    rw [h,h,C.realFrame_I,ha] at hj
    exact hj
  · intro hj
    refine ⟨⟨g.graphMap,C.rechart_smooth hc (smooth_graph P Q g),P.surjective,
      graphProjection P I C,e,graphProjection_onto P I C,?_,?_⟩,rfl⟩
    · intro x a ha
      change realD M E g.graphMap x (Complex.I • a) =
        (totalJ P Q I K).J (g.graphMap x) (realD M E g.graphMap x a)
      rw [h,h,C.realFrame_I]
      exact hj x ⟨C.realFrame x a,ha⟩
    · intro x a _ ha
      change realD M E g.graphMap x a = 0 at ha
      rw [h] at ha
      apply (C.realFrame x).injective
      apply graph_injective_derivative P Q g x
      rw [map_zero,map_zero]
      exact ha

theorem graph_subfibration (d : QuotientDbar P)
    (hd : BracketClosed B V (antiPlane P d)) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ∃ A' : Cover (dolbeaultJ P d).endomorphism M, A'.Smooth ∧
      (letI := A'.charts
       IsManifold 𝓘(ℂ,M) 1 X ∧ MDifferentiable 𝓘(ℂ,M) 𝓘(ℂ,B) P.f ∧
       ((∃ L : ImmersedFamily (totalJ P Q (dolbeaultJ P d) K) M X, L.u = g.graphMap) ↔
         g.FiberwiseHolomorphic)) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  obtain ⟨A',ha⟩ := (DolbeaultModel.cover_iff P d).mp hd
  exact ⟨A',ha,A'.manifold,DolbeaultModel.projection P d A',
    graphFamily_iff P Q _ K g A' ha⟩

end
end NonlinearBKNMorphism.Products
