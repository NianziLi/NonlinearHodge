import NonlinearBKNMorphism.Geometry.Products.ComplexBundle
import NonlinearBKNMorphism.Geometry.Subfibrations.JointTangent
import NonlinearBKNMorphism.Geometry.Subfibrations.TangentDolbeault

/-!
# The Dolbeault operator on a fiber product

The two projections determine the endomorphism. Their differentials
also detect smoothness on the tangent bundle, giving the actual quotient
operator before any choice of horizontal lift.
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

local instance productOperatorRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B


local notation "R" => FiberProduct P Q
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IZ" => 𝓘(ℝ,B × W)
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open NonlinearBKNMorphism.Graphs.Hamiltonian

set_option maxHeartbeats 1500000

def totalJ (I : TotalJ P) (K : TotalJ Q) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    TotalJ (productBundle P Q) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  refine ⟨(productJ P Q I K).J,(productJ P Q I K).sq,
    fun t => productJ_vertical P Q t I K,?_⟩
  intro t v
  refine (tangent_base P Q t _).symm.trans ?_
  refine (congrArg (baseD t) (productJ_val P Q t I K v)).trans ?_
  exact (pairJ_base t I K (tangentEquiv P Q t v)).trans
    (congrArg (fun b : B => Complex.I • b) (tangent_base P Q t v))

variable (d : QuotientDbar P) (e : QuotientDbar Q)

theorem smooth_totalJ :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ∀ (A : (x : R) → RealT B (V × W) x) (x : R), SmoothTangentAt B (V × W) A x →
      SmoothTangentAt B (V × W)
        (fun y => (totalJ P Q (dolbeaultJ P d) (dolbeaultJ Q e)).J y (A y)) x := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  intro A x h
  have ha := (ConnectionFields.section_iff A x).mp h
  have he := projections_pseudo P Q (dolbeaultJ P d) (dolbeaultJ Q e)
  have hs := product_smooth P Q
  apply (ConnectionFields.section_iff _ x).mpr
  apply hs.tangent_smooth_at _ x
  · have hb := ((hs.left.contMDiff_tangentMap (m := ∞) (by simp)) _).comp x ha
    apply ((Cartesian.tangent_dolbeault P d _).comp x hb).congr_of_eventuallyEq
    filter_upwards with y
    exact congrArg (fun a : B × V => (⟨y.val.1,a⟩ : TangentBundle IX X)) (he.1 y (A y))
  · have ht := ((hs.right.contMDiff_tangentMap (m := ∞) (by simp)) _).comp x ha
    apply ((Cartesian.tangent_dolbeault Q e _).comp x ht).congr_of_eventuallyEq
    filter_upwards with y
    exact congrArg (fun a : B × W => (⟨y.val.2,a⟩ : TangentBundle IZ Z)) (he.2 y (A y))

theorem existsUnique_productDbar :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ∃! δ : QuotientDbar (productBundle P Q), dolbeaultJ (productBundle P Q) δ =
      totalJ P Q (dolbeaultJ P d) (dolbeaultJ Q e) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  exact DolbeaultModel.existsUnique_operator_of_smooth _ (smooth_totalJ P Q d e)

def productDbar (d : QuotientDbar P) (e : QuotientDbar Q) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    QuotientDbar (productBundle P Q) :=
  (existsUnique_productDbar P Q d e).exists.choose

theorem productDbar_J :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    dolbeaultJ (productBundle P Q) (productDbar P Q d e) =
      totalJ P Q (dolbeaultJ P d) (dolbeaultJ Q e) :=
  (existsUnique_productDbar P Q d e).exists.choose_spec

end
end NonlinearBKNMorphism.Products
