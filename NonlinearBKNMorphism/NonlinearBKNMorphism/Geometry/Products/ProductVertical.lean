import NonlinearBKNMorphism.Geometry.Products.ProductConjugate
import NonlinearBKNMorphism.Geometry.Correspondence.HiggsTensorLift

/-! # The relative complex tangent is the direct sum on the fiber product -/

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

local instance productVerticalRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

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

theorem realPart_add (x : X) (a b : P.T10 x) :
    realVertical P x (a + b) = realVertical P x a + realVertical P x b :=
  Subtype.ext (vr_add a.val b.val)

theorem realPart_smul (x : X) (c : ℂ) (a : P.T10 x) :
    realVertical P x (c • a) =
      c.re • realVertical P x a + c.im • P.J x (realVertical P x a) := by
  rw [← realVertical_I]
  apply Subtype.ext
  change vr (c • a.val) = c.re • vr a.val + c.im • vr (Complex.I • a.val)
  rw [vr_smul,vr_smul,Complex.I_re,Complex.I_im,zero_smul,one_smul,
    zero_sub,smul_neg,sub_eq_add_neg]

theorem realPart_zero (x : X) : realVertical P x 0 = 0 := by
  have h := realPart_add P x 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

def verticalPair10 (t : R) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (T).T10 t ≃ₗ[ℂ] P.T10 t.val.1 × Q.T10 t.val.2 := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  let A := relativeEquiv P Q t
  let read := fun v : P.T10 t.val.1 × Q.T10 t.val.2 =>
    (realVertical P t.val.1 v.1, realVertical Q t.val.2 v.2)
  have inj : Function.Injective read := by
    intro a b e
    exact Prod.ext (realVertical_injective P _ (congrArg Prod.fst e))
      (realVertical_injective Q _ (congrArg Prod.snd e))
  let f := fun a : (T).T10 t =>
    (graph10 P t.val.1 (A (realVertical T t a)).1, graph10 Q t.val.2 (A (realVertical T t a)).2)
  have fe (a) : read (f a) = A (realVertical T t a) := rfl
  refine { toFun := f
           invFun := fun a => graph10 T t (A.symm (read a))
           left_inv := ?_
           right_inv := ?_
           map_add' := ?_
           map_smul' := ?_ }
  · intro a b
    apply inj
    erw [fe,realPart_add,map_add A]
    exact Prod.ext (realPart_add P t.val.1 (f a).1 (f b).1).symm (realPart_add Q t.val.2 (f a).2 (f b).2).symm
  · intro c a
    apply inj
    erw [fe,realPart_smul,map_add A,map_smul A,map_smul A]
    have e : A ((T).J t (realVertical T t a)) = verticalJ t (A (realVertical T t a)) :=
      relativeJ_val P Q t _
    erw [e]
    exact Prod.ext (realPart_smul P t.val.1 c (f a).1).symm (realPart_smul Q t.val.2 c (f a).2).symm
  · intro a
    apply realVertical_injective T t
    exact A.symm_apply_apply _
  · intro a
    apply inj
    exact A.apply_symm_apply _

theorem verticalPair10_real (t : R) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    ∀ a : (T).T10 t, relativeEquiv P Q t (realVertical T t a) =
      (realVertical P t.val.1 (verticalPair10 P Q t a).1,
        realVertical Q t.val.2 (verticalPair10 P Q t a).2) := by
  intro a
  rfl

theorem verticalPair10_inverse (t : R) (a : P.T10 t.val.1) (b : Q.T10 t.val.2) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    relativeEquiv P Q t (realVertical T t ((verticalPair10 P Q t).symm (a,b))) =
      (realVertical P t.val.1 a,realVertical Q t.val.2 b) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  rw [verticalPair10_real,LinearEquiv.apply_symm_apply]

variable (θ : AlmostHiggsField P) (η : AlmostHiggsField Q)
  (φ : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
  (ψ : (z : Z) → antiSpace B →ₗ[ℂ] Q.T10 z)
  (hs : SmoothConjugateField P φ) (hr : SmoothConjugateField Q ψ)

theorem productHiggs_pair (t : R) (b : B) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    verticalPair10 P Q t ((productHiggs P Q θ η).field t b) =
      (θ.field t.val.1 b,η.field t.val.2 b) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  have e := productHiggs_val P Q θ η t b
  exact Prod.ext (realVertical_injective P _ (congrArg Prod.fst e))
    (realVertical_injective Q _ (congrArg Prod.snd e))

theorem productConjugate_pair (t : R) (b : B) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    verticalPair10 P Q t (productConjugate P Q H G θ η φ ψ hs hr t (baseBar b)) =
      (φ t.val.1 (baseBar b),ψ t.val.2 (baseBar b)) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  have e := productConjugate_val P Q H G θ η φ ψ hs hr t b
  exact Prod.ext (realVertical_injective P _ (congrArg Prod.fst e))
    (realVertical_injective Q _ (congrArg Prod.snd e))

end
end NonlinearBKNMorphism.Products
