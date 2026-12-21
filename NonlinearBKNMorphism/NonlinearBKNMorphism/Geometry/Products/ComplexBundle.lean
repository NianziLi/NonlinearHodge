import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianBundle
import NonlinearBKNMorphism.Geometry.Products.GeometricTensors
import NonlinearBKNMorphism.Geometry.Products.SmoothTrivialization
import NonlinearBKNMorphism.Geometry.Correspondence.FormContinuity

/-! # The relative complex bundle on the fiber product -/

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


local notation "D" => B × V × W
local notation "ID" => 𝓘(ℝ,B × V × W)
local notation "IS" => 𝓘(ℝ,B)
local notation "IY" => 𝓘(ℝ,V)
local notation "IU" => 𝓘(ℝ,W)

open Set

theorem probes :
    letI := fiberAtlas (smoothPair P Q)
    Vertical.Probes (relativeJ P Q) := by
  let _ := fiberAtlas (smoothPair P Q)
  intro t
  obtain ⟨φ,hφ,h₁⟩ := bundle_probes P t.val.1
  obtain ⟨ψ,hψ,h₂⟩ := bundle_probes Q t.val.2
  let l := «over» P.f Q.f
  let r := forget P.f Q.f
  let k (x : FiberProduct P Q) := (φ (l x),ψ (r x))
  have hl := (product_smooth P Q).left
  have hr := (product_smooth P Q).right
  have h : ∀ᶠ x in 𝓝 t, ContMDiffAt ID 𝓘(ℝ,V × W) ∞ k x ∧
      (∀ v : verticalSpace B (V × W) (projection P Q) x,
        realD D (V × W) k x v.val =
          (realD (B × V) V φ x.val.1 (relativeEquiv P Q x v).1.val,
           realD (B × W) W ψ x.val.2 (relativeEquiv P Q x v).2.val)) ∧
      ∀ v : verticalSpace B (V × W) (projection P Q) x,
        realD D (V × W) k x (relativeJ P Q x v).val = Complex.I • realD D (V × W) k x v.val := by
    filter_upwards [(hl t).continuousAt.eventually h₁,(hr t).continuousAt.eventually h₂] with x hx hy
    have dl := hx.1.comp x (hl x)
    have dr := hy.1.comp x (hr x)
    have eq (v : verticalSpace B (V × W) (projection P Q) x) :
        realD D (V × W) k x v.val =
          (realD (B × V) V φ x.val.1 (relativeEquiv P Q x v).1.val,
           realD (B × W) W ψ x.val.2 (relativeEquiv P Q x v).2.val) := by
      have p := Vertical.paired dl dr v.val
      rw [realD_comp x (hx.1.mdifferentiableAt (by simp)) ((hl x).mdifferentiableAt (by simp)),
        realD_comp x (hy.1.mdifferentiableAt (by simp)) ((hr x).mdifferentiableAt (by simp))] at p
      exact p
    refine ⟨dl.prodMk_space dr,eq,?_⟩
    intro v
    rw [eq,eq,relativeJ_val]
    exact Prod.ext (hx.2 _) (hy.2 _)
  refine ⟨k,?_,h.mono fun _ hx => ⟨hx.1,hx.2.2⟩⟩
  intro v w hvw
  have hi := h.self_of_nhds.2.1
  have hw := (hi v).symm.trans (hvw.trans (hi w))
  exact (relativeEquiv P Q t).injective
    (Prod.ext (hφ (congrArg Prod.fst hw)) (hψ (congrArg Prod.snd hw)))

local instance chartsProdFiber : ChartedSpace (V × W) (Y × U) := prodChartedSpace V Y W U

local instance productComplexBaseSmooth : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

local instance smoothProdFiber : IsManifold 𝓘(ℝ,V × W) ∞ (Y × U) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod Y U

local instance baseRealRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

def productBundle :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ComplexFiberBundleOver B (V × W) (FiberProduct P Q) S (Y × U) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  have h := (probes P Q).frame (smooth_product_projection P Q)
  exact
    { f := projection P Q
      surjective := projection_surjective P Q
      smooth := smooth_product_projection P Q
      locallyTrivial := smooth_trivialization P Q
      J := relativeJ P Q
      square := relativeJ_square P Q
      smooth_J := Vertical.smooth h
      integrable := Vertical.integrable (relativeJ_square P Q) h }

end
end NonlinearBKNMorphism.Products
