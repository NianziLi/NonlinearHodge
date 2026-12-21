import NonlinearBKNMorphism.Geometry.Products.ComplexBundle
import NonlinearBKNMorphism.Geometry.Subfibrations.VerticalPullback

/-! # Orthogonal sum of the fiberwise Kähler metrics -/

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

variable (g : FiberwiseKahlerMetric P) (h : FiberwiseKahlerMetric Q)

def productMetric :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    FiberwiseKahlerMetric (productBundle P Q) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  let l (x : FiberProduct P Q) :
      verticalSpace B (V × W) (projection P Q) x →ₗ[ℝ] verticalSpace B V P.f x.val.1 :=
    (LinearMap.fst ℝ _ _).comp (relativeEquiv P Q x).toLinearMap
  let r (x : FiberProduct P Q) :
      verticalSpace B (V × W) (projection P Q) x →ₗ[ℝ] verticalSpace B W Q.f x.val.2 :=
    (LinearMap.snd ℝ _ _).comp (relativeEquiv P Q x).toLinearMap
  have h₁ := VerticalForms.regular_pull (productBundle P Q) P g («over» P.f Q.f)
    l (product_smooth P Q).left (fun _ _ => rfl)
  have h₂ := VerticalForms.regular_pull (productBundle P Q) Q h (forget P.f Q.f)
    r (product_smooth P Q).right (fun _ _ => rfl)
  exact VerticalForms.metric (productBundle P Q) (fun x => relativeForm P Q x g h)
    (h₁.add h₂) (fun x => relativeForm_alt P Q x g h)
    (fun x => relativeForm_invariant P Q x g h) (fun x => relativeForm_pos P Q x g h)

theorem productMetric_apply (t : FiberProduct P Q) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ∀ v w, (productMetric P Q g h).omegaRel.form t v w =
      g.omegaRel.form t.val.1 (relativeEquiv P Q t v).1 (relativeEquiv P Q t w).1 +
      h.omegaRel.form t.val.2 (relativeEquiv P Q t v).2 (relativeEquiv P Q t w).2 := by
  intro v w
  rfl

end
end NonlinearBKNMorphism.Products
