import NonlinearBKNMorphism.Geometry.Products.ProductDolbeault
import NonlinearBKNMorphism.Geometry.Correspondence.SubfibrationGeometry

/-! # The vertical differential and complex structure of the graph -/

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

local instance graphAxesRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local notation "E" => B × V × W

local notation "R" => FiberProduct P Q
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open NonlinearBKNMorphism.Graphs.Hamiltonian

set_option maxHeartbeats 1500000


variable (I : TotalJ P) (K : TotalJ Q) (g : SmoothMorphism P Q)
local notation "T" => productBundle P Q

theorem graph_differential_val (x : X) (v : B × V) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (tangentEquiv P Q (g.graphMap x)
      ((totalJ P Q I K).J (g.graphMap x) (realD (B × V) E g.graphMap x v))).val =
      (I.J x v,K.J (g.map x) (g.d x v)) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  have h := productJ_val P Q (g.graphMap x) I K (realD (B × V) E g.graphMap x v)
  refine (congrArg Subtype.val h).trans ?_
  exact congrArg (fun a : (B × V) × (B × W) => (I.J x a.1,K.J (g.map x) a.2))
    (tangent_graph P Q g x v)

theorem graph_vertical_iff :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (∀ x (v : verticalSpace B V P.f x), realD (B × V) E g.graphMap x (I.J x v.val) =
      (totalJ P Q I K).J (g.graphMap x) (realD (B × V) E g.graphMap x v.val)) ↔
    g.FiberwiseHolomorphic := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  constructor
  · intro h x v
    apply Subtype.ext
    have e := tangent_graph P Q g x (I.J x v.val)
    erw [h x v,graph_differential_val] at e
    have he : g.d x (I.J x v.val) = K.J (g.map x) (g.dv x v).val :=
      congrArg Prod.snd e.symm
    rw [I.vertical,K.vertical] at he
    exact he
  · intro h x v
    apply (tangentEquiv P Q (g.graphMap x)).injective
    apply Subtype.ext
    refine (tangent_graph P Q g x _).trans ?_
    refine Eq.trans ?_ (graph_differential_val P Q I K g x v.val).symm
    refine Prod.ext rfl ?_
    change g.d x (I.J x v.val) = K.J (g.map x) (g.dv x v).val
    rw [I.vertical,K.vertical]
    exact congrArg Subtype.val (h x v)

theorem graph_relative (x : X) (v : verticalSpace B V P.f x) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ∃ w : verticalSpace B (V × W) (T).f (g.graphMap x),
      w.val = realD (B × V) E g.graphMap x v.val ∧
      relativeEquiv P Q (g.graphMap x) w = (v,g.dv x v) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  let w := (relativeEquiv P Q (g.graphMap x)).symm (v,g.dv x v)
  have hw : relativeEquiv P Q (g.graphMap x) w = (v,g.dv x v) :=
    (relativeEquiv P Q (g.graphMap x)).apply_symm_apply _
  refine ⟨w,?_,hw⟩
  apply (tangentEquiv P Q (g.graphMap x)).injective
  apply Subtype.ext
  refine Eq.trans ?_ (tangent_graph P Q g x v.val).symm
  exact congrArg (fun p : verticalPair P Q (g.graphMap x) => (p.1.val,p.2.val)) hw

end
end NonlinearBKNMorphism.Products
