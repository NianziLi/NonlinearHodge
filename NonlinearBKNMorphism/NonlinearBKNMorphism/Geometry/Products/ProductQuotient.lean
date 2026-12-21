import NonlinearBKNMorphism.Geometry.Correspondence.QuotientOperators
import NonlinearBKNMorphism.Geometry.Products.ProductConnection
import NonlinearBKNMorphism.Geometry.Products.ProductDolbeault

/-!
# The connection and the Dolbeault operator of a fiber product

The two quotient operators associated with the lifts on the factors
determine the quotient of the product lift.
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

local instance operatorRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local notation "E" => B × V × W


local notation "R" => FiberProduct P Q
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IZ" => 𝓘(ℝ,B × W)
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open NonlinearBKNMorphism.Graphs.Hamiltonian

set_option maxHeartbeats 1500000


open SmoothMorphism
variable (H : RealConnection B V P.f) (G : RealConnection B W Q.f)

theorem totalJ_horizontal (t : R) (b : B) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (totalJ P Q (Graphs.inducedJ P H) (Graphs.inducedJ Q G)).J t
      ((productConnection P Q H G).lift t b) =
        (productConnection P Q H G).lift t (Complex.I • b) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  let L := realHorizontal P H
  let K := realHorizontal Q G
  apply (tangentEquiv P Q t).injective
  refine (productJ_val P Q t (Graphs.inducedJ P H) (Graphs.inducedJ Q G)
    (productLift P Q t L K b)).trans ?_
  refine Eq.trans ?_ (productLift_val P Q t L K (Complex.I • b)).symm
  rw [productLift_val]
  apply Subtype.ext
  exact Prod.ext (splitJ_lift P H t.val.1 b) (splitJ_lift Q G t.val.2 b)

theorem productDbar_eq (d : QuotientDbar P) (e : QuotientDbar Q)
    (hd : InducesDbar P H d) (he : InducesDbar Q G e) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    productDbar P Q d e =
      RealConnection.quotientDbar (productBundle P Q) (productConnection P Q H G) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  let T := productBundle P Q
  let L := productConnection P Q H G
  refine (existsUnique_productDbar P Q d e).unique (productDbar_J P Q d e) ?_
  rw [← inducedJ_eq_dolbeault (P := T) L _ (RealConnection.inducesDbar T L),
    ← inducedJ_eq_dolbeault (P := P) H d hd,
    ← inducedJ_eq_dolbeault (P := Q) G e he]
  have h : (totalJ P Q (Graphs.inducedJ P H) (Graphs.inducedJ Q G)).J =
      (Graphs.inducedJ T L).J :=
    funext fun t => LinearMap.ext
      (Graphs.inducedJ_unique T L _ (totalJ_horizontal P Q H G) t)
  suffices ∀ i j : TotalJ T, i.J = j.J → i = j from this _ _ h.symm
  rintro ⟨i,_,_,_⟩ ⟨j,_,_,_⟩ hij
  cases hij
  rfl

end
end NonlinearBKNMorphism.Products
