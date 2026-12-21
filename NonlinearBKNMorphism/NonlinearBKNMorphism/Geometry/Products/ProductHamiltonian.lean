import NonlinearBKNMorphism.Geometry.Products.ProductRealSpace
import NonlinearBKNMorphism.Geometry.Products.ProductPreservation
import NonlinearBKNMorphism.Geometry.Correspondence.FiberPrimitive
import NonlinearBKNMorphism.Geometry.Products.ProductComoment

/-! # Split Hamiltonian fields, without compactness or a mean-zero hypothesis -/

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

local instance productHamiltonianRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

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

theorem split_exactDomain (s : S) (a : FiberSections P s) (b : FiberSections Q s)
    (ha : (fun x : {x : X // P.f x = s} => ((realVertical P x.val (a x)).val : B × V)) ∈ exactDomain P g H s)
    (hb : (fun z : {z : Z // Q.f z = s} => ((realVertical Q z.val (b z)).val : B × W)) ∈ exactDomain Q h G s) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (fun t : {t : R // (T).f t = s} =>
      ((realVertical T t.val (splitSections P Q s (a,b) t)).val : E)) ∈
      exactDomain T gh AB s := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  let F := RealFiber.slice T gh AB s
  let q : Y × U → {x : X // P.f x = s} :=
    fun y => ⟨(F.incl y).val.1,(F.e y).property⟩
  let r : Y × U → {z : Z // Q.f z = s} :=
    fun y => ⟨(F.incl y).val.2,(F.incl y).property.symm.trans (F.e y).property⟩
  have d := product_smooth P Q
  obtain ⟨u,hu,eu⟩ := exactDomain_pull (P := P) ha q (d.left.comp F.smooth)
  obtain ⟨v,hv,ev⟩ := exactDomain_pull (P := Q) hb r (d.right.comp F.smooth)
  refine ⟨fun t => (realVertical T t.val (splitSections P Q s (a,b) t)).property,
    u + v,hu.add hv,?_⟩
  intro y
  apply ContinuousLinearMap.ext
  intro w
  let t := F.incl y
  let l : E := (realVertical T t (splitSections P Q s (a,b) (F.e y))).val
  let z := D (V × W) E F.incl y w
  have e := verticalPair10_inverse P Q t (a (q y)) (b (r y))
  have h₁ : D E (B × V) π₁ t l = (realVertical P (q y).val (a (q y))).val :=
    congrArg (fun p : verticalPair P Q t => p.1.val) e
  have h₂ : D E (B × W) π₂ t l = (realVertical Q (r y).val (b (r y))).val :=
    congrArg (fun p : verticalPair P Q t => p.2.val) e
  have e₁ : D (V × W) (B × V) (fun y => (q y).val) y w = D E (B × V) π₁ t z :=
    DFunLike.congr_fun (mfderiv_comp y ((d.left t).mdifferentiableAt (by simp))
      ((F.smooth y).mdifferentiableAt (by simp))) w
  have e₂ : D (V × W) (B × W) (fun y => (r y).val) y w = D E (B × W) π₂ t z :=
    DFunLike.congr_fun (mfderiv_comp y ((d.right t).mdifferentiableAt (by simp))
      ((F.smooth y).mdifferentiableAt (by simp))) w
  have e₀ : connectionTwo gh AB t ![l,z] =
      connectionTwo g H t.val.1 ![D E (B × V) π₁ t l,D E (B × V) π₁ t z] +
      connectionTwo h G t.val.2 ![D E (B × W) π₂ t l,D E (B × W) π₂ t z] := by
    rw [connectionTwo_product]
    exact (productTwo_apply P Q (Ω := connectionTwo g H) (η := connectionTwo h G)
      t l z).trans (productForm_val P Q t _ _ l z)
  refine (DFunLike.congr_fun (mfderiv_add (hu y) (hv y)) w).trans ?_
  change D (V × W) ℝ u y w + D (V × W) ℝ v y w = -connectionTwo gh AB t ![l,z]
  rw [eu,ev,e₀,h₁,h₂,e₁,e₂,neg_add]
  rfl

variable {θ : AlmostHiggsField P} {η : AlmostHiggsField Q}
    (d : RealFormData P θ) (e : RealFormData Q η)

theorem productRealSpace_hamiltonians (ha : d.HasHamiltonians g H)
    (hb : e.HasHamiltonians h G) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ∀ s, ∀ A ∈ productRealSpace P Q d e s,
      (fun t : {t : R // (T).f t = s} => ((realVertical T t.val (A t)).val : E)) ∈ exactDomain T gh AB s := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  rintro s _ ⟨⟨a,b⟩,hab,rfl⟩
  exact split_exactDomain P Q H G g h s a b (ha s a hab.1) (hb s b hab.2)

end
end NonlinearBKNMorphism.Products