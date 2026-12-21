import NonlinearBKNMorphism.Geometry.Products.ProductIntegrable
import NonlinearBKNMorphism.Geometry.Products.ProductDolbeault

/-! # Holomorphicity of the fiber product and both projections -/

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

local instance holomorphicRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local notation "E" => B × V × W


local notation "R" => FiberProduct P Q
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open NonlinearBKNMorphism.Graphs.Hamiltonian

set_option maxHeartbeats 1500000


variable (d : QuotientDbar P) (e : QuotientDbar Q)
  (hd : BracketClosed B V (antiPlane P d)) (he : BracketClosed B W (antiPlane Q e))

local notation "T" => productBundle P Q
local notation "δ" => productDbar P Q d e

include hd he

theorem productDbar_integrable :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    BracketClosed B (V × W) (antiPlane T δ) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  apply product_integrable P Q d e hd he
  rw [productDbar_J]
  rfl

/-- The induced complex structure realizes the product quotient operator.
The projection to the base and both maps to the factors are holomorphic
in the same atlas. -/
theorem productDbar_holomorphic :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ∃ (A : Cover (dolbeaultJ P d).endomorphism (Model (B × V)))
      (B' : Cover (dolbeaultJ Q e).endomorphism (Model (B × W)))
      (C : Cover (dolbeaultJ T δ).endomorphism (Model E)),
      A.Smooth ∧ B'.Smooth ∧ C.Smooth ∧
      (letI := A.charts
       letI := B'.charts
       letI := C.charts
       IsManifold 𝓘(ℂ,Model E) 1 R ∧
       MDifferentiable 𝓘(ℂ,Model E) 𝓘(ℂ,B) (projection P Q) ∧
       MDifferentiable 𝓘(ℂ,Model E) 𝓘(ℂ,Model (B × V)) («over» P.f Q.f) ∧
       MDifferentiable 𝓘(ℂ,Model E) 𝓘(ℂ,Model (B × W)) (forget P.f Q.f)) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  obtain ⟨A,hA⟩ := (DolbeaultModel.cover_iff P d).mp hd
  obtain ⟨B',hB⟩ := (DolbeaultModel.cover_iff Q e).mp he
  obtain ⟨C,hC⟩ := (DolbeaultModel.cover_iff T δ).mp (productDbar_integrable P Q d e hd he)
  refine ⟨A,B',C,hA,hB,hC,C.manifold,DolbeaultModel.projection T δ C,?_⟩
  have h := projections_pseudo P Q (dolbeaultJ P d) (dolbeaultJ Q e)
  have hs := product_smooth P Q
  have p : PseudoHolomorphic (Cartesian.onTotal T (dolbeaultJ T δ))
      (Cartesian.onTotal P (dolbeaultJ P d)) («over» P.f Q.f) ∧
      PseudoHolomorphic (Cartesian.onTotal T (dolbeaultJ T δ))
      (Cartesian.onTotal Q (dolbeaultJ Q e)) (forget P.f Q.f) := by
    rw [productDbar_J]
    exact h
  exact ⟨C.holomorphic A (hs.left.mdifferentiable (by simp)) p.1,
    C.holomorphic B' (hs.right.mdifferentiable (by simp)) p.2⟩

end
end NonlinearBKNMorphism.Products
