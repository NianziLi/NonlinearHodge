import NonlinearBKNMorphism.Geometry.Products.ProductVertical
import NonlinearBKNMorphism.Geometry.Correspondence.RealFormConjugation

/-! # The direct sum of the real spaces of sections in Lemma 6.2 -/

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

local instance productRealRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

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

def splitSections (s : S) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    FiberSections P s × FiberSections Q s →ₗ[ℂ] FiberSections T s := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  refine { toFun := fun a t => (verticalPair10 P Q t.val).symm
             (a.1 ⟨t.val.val.1,t.property⟩,a.2 ⟨t.val.val.2,t.val.property.symm.trans t.property⟩)
           map_add' := ?_
           map_smul' := ?_ }
  · intro a b
    funext t
    exact map_add (verticalPair10 P Q t.val).symm
      (a.1 ⟨_,t.property⟩,a.2 ⟨_,t.val.property.symm.trans t.property⟩)
      (b.1 ⟨_,t.property⟩,b.2 ⟨_,t.val.property.symm.trans t.property⟩)
  · intro c a
    funext t
    exact map_smul (verticalPair10 P Q t.val).symm c
      (a.1 ⟨_,t.property⟩,a.2 ⟨_,t.val.property.symm.trans t.property⟩)

theorem splitSections_injective (s : S) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    Function.Injective (splitSections P Q s) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  intro a b h
  apply Prod.ext
  · funext x
    obtain ⟨z,hz⟩ := Q.surjective s
    let t : R := ⟨(x.val,z),x.property.trans hz.symm⟩
    exact congrArg Prod.fst ((verticalPair10 P Q t).symm.injective (congrFun h ⟨t,x.property⟩))
  · funext z
    obtain ⟨x,hx⟩ := P.surjective s
    let t : R := ⟨(x,z.val),hx.trans z.property.symm⟩
    exact congrArg Prod.snd ((verticalPair10 P Q t).symm.injective (congrFun h ⟨t,hx⟩))

variable {θ : AlmostHiggsField P} {η : AlmostHiggsField Q}
    (d : RealFormData P θ) (e : RealFormData Q η)

def productRealSpace (s : S) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    Submodule ℝ (FiberSections T s) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  exact ((d.k s).prod (e.k s)).map ((splitSections P Q s).restrictScalars ℝ)

theorem productRealSpace_totallyReal (s : S) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ∀ A ∈ productRealSpace P Q d e s, Complex.I • A ∈ productRealSpace P Q d e s → A = 0 := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,h⟩
  change splitSections P Q s b = Complex.I • splitSections P Q s a at h
  rw [← map_smul] at h
  have he := splitSections_injective P Q s h
  subst b
  have hz : a = 0 := Prod.ext (d.totallyReal s a.1 ha.1 hb.1) (e.totallyReal s a.2 ha.2 hb.2)
  rw [hz,map_zero]

set_option synthInstance.maxHeartbeats 200000 in
theorem product_intrinsic :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ∀ s b, (fun t : {y : R // (T).f y = s} =>
      Hamiltonian.intrinsic (productHiggs P Q θ η)
        (productConjugate P Q H G θ η d.conjugate e.conjugate d.smooth e.smooth)
        t.val b) ∈ productRealSpace P Q d e s := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  intro s b
  refine ⟨(fun x => Hamiltonian.intrinsic θ d.conjugate x.val b,
    fun z => Hamiltonian.intrinsic η e.conjugate z.val b),
    ⟨d.intrinsic_mem s b,e.intrinsic_mem s b⟩,?_⟩
  funext t
  apply (verticalPair10 P Q t.val).injective
  refine ((verticalPair10 P Q t.val).apply_symm_apply _).trans ?_
  rw [Hamiltonian.intrinsic,map_smul,map_sub,productHiggs_pair,productConjugate_pair]
  rfl

end
end NonlinearBKNMorphism.Products
