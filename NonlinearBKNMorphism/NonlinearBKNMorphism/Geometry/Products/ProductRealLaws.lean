import NonlinearBKNMorphism.Geometry.Products.ProductRealForm
import NonlinearBKNMorphism.Geometry.Products.ProductHamiltonian

/-! # Hamiltonian and comoment conditions for arbitrary product real forms -/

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

local instance productRealLawRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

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

open AdaptedCoordinates


open Coupling Coupling.Global

variable (g : FiberwiseKahlerMetric P) (h : FiberwiseKahlerMetric Q)

local notation "π₁" => «over» P.f Q.f
local notation "π₂" => forget P.f Q.f
local notation "AB" => productConnection P Q H G
local notation "gh" => productMetric P Q g h


private theorem field_mem {S M N : Type*} {B V W : Type u}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace M] [ChartedSpace (B × V) M]
    [TopologicalSpace N] [ChartedSpace (B × W) N]
    {f : M → S} {p : N → S} {s : S} (r : FieldProjection B V W f p)
    (m : FiberComoment B W p) (A : {t : M // f t = s} → B × V)
    (C : {x : N // p x = s} → B × W) (hc : C ∈ m.space s)
    (he : ∀ t : {t : M // f t = s}, D (B × V) (B × W) r.π t.val (A t) =
      C ⟨r.π t.val,(r.over_base _).trans t.property⟩) :
    A ∈ r.space m s := by
  have h : r.onFiber s A = C := by
    funext x
    refine (he ⟨r.pick x.val,(r.pick_base x.val).trans x.property⟩).trans ?_
    exact congrArg C (Subtype.ext (r.pick_eq x.val))
  refine ⟨h.symm ▸ hc,?_⟩
  intro t
  rw [h]
  exact he t

variable {θ : AlmostHiggsField P} {η : AlmostHiggsField Q}
    (d : RealFormData P θ) (e : RealFormData Q η)
    [PreconnectedSpace Y] [PreconnectedSpace U]

theorem product_hasHamiltonians (ha : d.HasHamiltonians g H) (hb : e.HasHamiltonians h G) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (productRealForm P Q H G d e).HasHamiltonians gh AB :=
  productRealSpace_hamiltonians P Q H G g h d e ha hb

theorem product_isHamiltonian [CompactSpace Y] [CompactSpace U]
    (ha : d.IsHamiltonian g H) (hb : e.IsHamiltonian h G) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (productRealForm P Q H G d e).IsHamiltonian gh AB := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  exact ((productRealForm P Q H G d e).hasHamiltonians_iff).mp
    (product_hasHamiltonians P Q H G g h d e (d.hasHamiltonians_iff.mpr ha)
      (e.hasHamiltonians_iff.mpr hb))

theorem product_inDomain {m : FiberComoment B V P.f} {n : FiberComoment B W Q.f}
    (ha : d.InDomain m) (hb : e.InDomain n) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (productRealForm P Q H G d e).InDomain (productComoment P Q m n) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  rintro s _ ⟨⟨a,b⟩,hab,rfl⟩
  let A : {t : R // projection P Q t = s} → E :=
    fun t => (realVertical T t.val (splitSections P Q s (a,b) t)).val
  have he (t : {t : R // projection P Q t = s}) := verticalPair10_inverse P Q t.val
    (a ⟨t.val.val.1,t.property⟩) (b ⟨t.val.val.2,t.val.property.symm.trans t.property⟩)
  exact ⟨field_mem (fieldLeft P Q) m A _ (ha s a hab.1) (fun t =>
      congrArg (fun v : verticalPair P Q t.val => v.1.val) (he t)),
    field_mem (fieldRight P Q) n A _ (hb s b hab.2) (fun t =>
      congrArg (fun v : verticalPair P Q t.val => v.2.val) (he t))⟩

end
end NonlinearBKNMorphism.Products