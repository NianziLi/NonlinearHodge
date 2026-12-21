import NonlinearBKNMorphism.Geometry.Products.ProductSections
import NonlinearBKNMorphism.Geometry.Products.ProductRealSpace

/-! # Real forms and their conjugates on a product -/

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

local instance productRealFormRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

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

open TopologicalSpace

variable {θ : AlmostHiggsField P} {η : AlmostHiggsField Q}
    (d : RealFormData P θ) (e : RealFormData Q η)

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 3500000

/-- Use the concatenated lists of sections on intersections of patches.
The sections retain their original base coefficients. -/
def productRealForm [PreconnectedSpace Y] [PreconnectedSpace U] :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    RealFormData T (productHiggs P Q θ η) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  let patch := fun i => d.patch i ⊓ e.patch i
  let left (i : S) (j : Fin (d.rank i)) : (T).OnPreimage (patch i) :=
    fun t ht => (verticalPair10 P Q t).symm (d.frame i j t.val.1 ht.1,0)
  let right (i : S) (j : Fin (e.rank i)) : (T).OnPreimage (patch i) :=
    fun t ht => (verticalPair10 P Q t).symm
      (0,e.frame i j t.val.2 (t.property ▸ (show P.f t.val.1 ∈ e.patch i from ht.2)))
  refine { k := productRealSpace P Q d e
           totallyReal := productRealSpace_totallyReal P Q d e
           patch := patch
           mem := fun s => ⟨d.mem s,e.mem s⟩
           rank := fun i => d.rank i + e.rank i
           frame := fun i => Fin.append (left i) (right i)
           section_mem := ?_
           real_mem := ?_
           coeff := fun i => Fin.append (d.coeff i) (e.coeff i)
           regular := ?_
           expansion := ?_ }
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      let a := P.restrict (show patch i ≤ d.patch i from inf_le_left)
        ⟨d.frame i j,d.section_mem i j⟩
      have h := join_section P Q H G (patch i) a.val (fun _ _ => 0) a.property (section_zero Q (patch i))
      exact h
    | right j =>
      rw [Fin.append_right]
      let b := Q.restrict (show patch i ≤ e.patch i from inf_le_right)
        ⟨e.frame i j,e.section_mem i j⟩
      have h := join_section P Q H G (patch i) (fun _ _ => 0) b.val (section_zero P (patch i)) b.property
      exact h
  · intro i j s hs
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact ⟨(fun y => d.frame i j y.val (y.property.symm ▸ hs.1),0),⟨d.real_mem i j s hs.1,(e.k s).zero_mem⟩,rfl⟩
    | right j =>
      rw [Fin.append_right]
      exact ⟨(0,fun y => e.frame i j y.val (y.property.symm ▸ hs.2)),⟨(d.k s).zero_mem,e.real_mem i j s hs.2⟩,rfl⟩
  · intro i j s b r hr h
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      exact d.regular i j s b r hr.1 h
    | right j =>
      simp only [Fin.append_right]
      exact e.regular i j s b r hr.2 h
  · intro i t ht b
    apply (verticalPair10 P Q t).injective
    rw [productHiggs_pair,Fin.sum_univ_add,map_add,map_sum,map_sum]
    simp only [Fin.append_left,Fin.append_right,left,right,map_smul,LinearEquiv.apply_symm_apply]
    have h₁ := d.expansion i t.val.1 ht.1 b
    have hz : Q.f t.val.2 ∈ e.patch i := t.property ▸ (show P.f t.val.1 ∈ e.patch i from ht.2)
    have h₂ := e.expansion i t.val.2 hz b
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.fst_sum,Prod.smul_fst,smul_zero,Finset.sum_const_zero,add_zero]
      exact h₁
    · simp only [Prod.snd_add,Prod.snd_sum,Prod.smul_snd,smul_zero,Finset.sum_const_zero,zero_add]
      rw [h₂]
      exact Finset.sum_congr rfl fun j _ =>
        congrArg (fun s => e.coeff i j s b • e.frame i j t.val.2 hz) t.property.symm

theorem productRealForm_conjugate [PreconnectedSpace Y] [PreconnectedSpace U] :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (productRealForm P Q H G d e).conjugate =
      productConjugate P Q H G θ η d.conjugate e.conjugate d.smooth e.smooth := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  exact ((productRealForm P Q H G d e).conjugate_unique
    (product_intrinsic P Q H G d e)).symm

end
end NonlinearBKNMorphism.Products
