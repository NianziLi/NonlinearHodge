import NonlinearBKNMorphism.Geometry.Products.ComplexBundle
import NonlinearBKNMorphism.Geometry.Subfibrations.JointCover

/-! # Integrable products and holomorphic projections -/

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

local instance productIntegrableRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local notation "A" => B × V
local notation "C" => B × W
local notation "E" => B × V × W

theorem product_cover (I : TotalJ P) (J : TotalJ Q)
    (R : Cover I.endomorphism (Model A)) (hR : R.Smooth)
    (T : Cover J.endomorphism (Model C)) (hT : T.Smooth) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ∃ U : Cover (fun t => (productJ P Q I J).J t) (Model E), U.Smooth ∧
      (letI := U.charts
       letI := R.charts
       letI := T.charts
       IsManifold 𝓘(ℂ,Model E) 1 (FiberProduct P Q) ∧
       MDifferentiable 𝓘(ℂ,Model E) 𝓘(ℂ,Model A) («over» P.f Q.f) ∧
       MDifferentiable 𝓘(ℂ,Model E) 𝓘(ℂ,Model C) (forget P.f Q.f)) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  have hs := product_smooth P Q
  have h := projections_pseudo P Q I J
  obtain ⟨D,hD⟩ := cover_of_joint_injection (J := fun t => (productJ P Q I J).J t)
    R T hR hT hs.left hs.right hs.injection h.1 h.2
  exact ⟨D,hD,D.manifold,D.holomorphic R (hs.left.mdifferentiable (by simp)) h.1,
    D.holomorphic T (hs.right.mdifferentiable (by simp)) h.2⟩

theorem product_integrable (d : QuotientDbar P) (e : QuotientDbar Q)
    (hd : BracketClosed B V (antiPlane P d))
    (he : BracketClosed B W (antiPlane Q e)) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ∀ f : QuotientDbar (productBundle P Q),
      (dolbeaultJ (productBundle P Q) f).J =
        (productJ P Q (dolbeaultJ P d) (dolbeaultJ Q e)).J →
      BracketClosed B (V × W) (antiPlane (productBundle P Q) f) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  intro f hf
  rw [DolbeaultModel.cover_iff]
  obtain ⟨R,hR⟩ := (DolbeaultModel.cover_iff P d).mp hd
  obtain ⟨T,hT⟩ := (DolbeaultModel.cover_iff Q e).mp he
  obtain ⟨D,hD,_⟩ := product_cover P Q _ _ R hR T hT
  unfold TotalJ.endomorphism
  rw [hf]
  exact ⟨D,hD⟩

end
end NonlinearBKNMorphism.Products
