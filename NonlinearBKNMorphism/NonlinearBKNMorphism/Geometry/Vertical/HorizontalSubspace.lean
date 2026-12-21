import NonlinearBKNMorphism.Geometry.Vertical.CanonicalChange
import NonlinearBKNMorphism.Geometry.Vertical.OperatorSmooth

/-!
# The intrinsic horizontal subspace and its vertical projection

The pair of quotient splittings gives an actual horizontal subspace
on complexified tangent vectors. Real vertical defects transform by
the holomorphic fiber Jacobian, so their (1,0) projection is intrinsic.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Vertical.Native
open Linearization Linearization.Curved

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f}


local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)
local notation "IW" => 𝓘(ℝ,B × W)

variable [IsScalarTower ℝ ℂ W]


open NzLean.ComplexGeometry.AssociatedBundle
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open Complex

variable (C C' : ProductChart P W) (A : AlmostConnection P) (D : QuotientDbar P)
    {x : X} {y : B × W}

local instance horizontalDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

def horizontalSymbol (y : B × W) : B →L[ℝ] W := by
  classical
  by_cases hy : y ∈ C.c.target
  · exact LinearMap.toContinuousLinearMap (𝕜 := ℝ) {
      toFun := fun b => horizontal C A D b y
      map_add' := fun b c => (horizontal_linear C A D hy b c 1).1
      map_smul' := fun r b => (horizontal_linear C A D hy b 0 r).2 }
  · exact 0

theorem horizontalSymbol_eq (h : y ∈ C.c.target) (b : B) :
    horizontalSymbol C A D y b = horizontal C A D b y := by
  classical
  unfold horizontalSymbol
  rw [dite_eq_left h]
  rfl

theorem horizontalSymbol_smooth [IsManifold 𝓘(ℝ,B) ∞ S] (h : x ∈ C.c.source) :
    ContDiffAt ℝ ∞ (horizontalSymbol C A D) (C.c x) := by
  refine contDiffAt_clm_of_apply _ _ fun b => ?_
  apply (horizontal_smooth C A D h b).congr_of_eventuallyEq
  filter_upwards [C.c.open_target.eventually_mem (C.c.map_source h)] with z hz
  exact horizontalSymbol_eq C A D hz b

def residual (x : X) (v : RealT B V x) : W :=
  defectVector (E := B × V) C A D id x v

theorem residual_change (h : x ∈ C.c.source) (h' : x ∈ C'.c.source) (v : RealT B V x) :
    residual C' A D x v =
      verticalD (C.transition C') (C.c x) (residual C A D x v) := by
  let t := C.c x
  let b : B × W := direction (E := B × V) C id x v
  let F := horizontal C A D b.1 t
  have hb := direction_change C C' (E := B × V) id (s := x) h h' mdifferentiableAt_id v
  have hd := exchange_derivative C C' h h'
  rw [id_eq,hd.fderiv] at hb
  have he : horizontal C' A D (fderiv ℂ (C.baseTransition C') t.1 b.1) (C'.c x) =
      fderiv ℝ (C.transition C') t (b.1,F) := by
    rw [← exchange_chart C C' h h']
    exact (horizontal_change C C' A D h h' b.1).self_of_nhds
  unfold residual defectVector
  rw [hb]
  change fderiv ℝ (C.transition C') t b -
    horizontal C' A D (fderiv ℂ (C.baseTransition C') t.1 b.1) (C'.c x) =
      verticalD (C.transition C') t (b.2-F)
  rw [he,← map_sub]
  have e : b - (b.1,F) = (0,b.2-F) := Prod.ext (sub_self b.1) rfl
  rw [e]
  exact vertical_eq (C.transition_near C' h h').self_of_nhds _

def HorizontalAt (x : X) (b : ComplexTangent B V x) : Prop :=
  ∀ C : ProductChart P W, x ∈ C.c.source →
    residual C A D x (vr b) = 0 ∧ residual C A D x (vi b) = 0

theorem horizontalAt_iff (h : x ∈ C.c.source) (b : ComplexTangent B V x) :
    HorizontalAt (W := W) A D x b ↔
      residual C A D x (vr b) = 0 ∧ residual C A D x (vi b) = 0 := by
  refine ⟨fun e => e C h,?_⟩
  rintro ⟨er,ei⟩ C' h'
  rw [residual_change C C' A D h h',residual_change C C' A D h h',er,ei,map_zero]
  exact ⟨rfl,rfl⟩

def projectedIn (h : x ∈ C.c.source) (b : ComplexTangent B V x) : P.T10 x :=
  (C.frame h).symm (splitC false (residual C A D x (vr b)) (residual C A D x (vi b)))

theorem projectedIn_change (h : x ∈ C.c.source) (h' : x ∈ C'.c.source)
    (b : ComplexTangent B V x) : projectedIn C A D h b = projectedIn C' A D h' b := by
  apply (C'.frame h').injective
  rw [C.frame_change C' h h']
  unfold projectedIn
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
    residual_change C C' A D h h',residual_change C C' A D h h']
  exact (splitC_map (verticalD (C.transition C') (C.c x)).toLinearMap false _ _).symm

end NonlinearBKNMorphism.Vertical.Native
