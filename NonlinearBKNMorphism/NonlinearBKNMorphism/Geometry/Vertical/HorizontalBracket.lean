import NonlinearBKNMorphism.Geometry.Vertical.HorizontalProjection
import NonlinearBKNMorphism.Geometry.Vertical.HorizontalSubspace
import NonlinearBKNMorphism.Geometry.Vertical.ComplexCovariant
import NonlinearBKNMorphism.Geometry.Vertical.MixedBracket
import NonlinearBKNMorphism.Geometry.Vertical.FieldExtension

/-!
# The horizontal part of the vertical connection

For an arbitrary smooth complex horizontal germ, the scalar commutator
with a vertical field projects to the constructed covariant derivative.
Both horizontal type components are allowed to vary with the fiber.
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
open Complex

variable (C : ProductChart P W) (A : AlmostConnection P) (D : QuotientDbar P)
    {x : X} (U : ∀ q, P.T10 q) (Z : ∀ q : X, ComplexTangent B V q)

theorem residual_eq (h : x ∈ C.c.source) (v : RealT B V x) :
    residual C A D x v =
      verticalSlot (horizontalSymbol C A D (C.c x)) (mfderiv IX IW C.c x v) := by
  let u : B × W := mfderiv IX IW C.c x v
  change u.2 - horizontal C A D u.1 (C.c x) = u.2 - horizontalSymbol C A D (C.c x) u.1
  rw [horizontalSymbol_eq C A D (C.c.map_source h)]

private theorem horizontal_push (h : x ∈ C.c.source)
    (hZ : ∀ᶠ q in 𝓝 x, HorizontalAt (W := W) A D q (Z q)) :
    let X₀ := pushT C (fun y => vr (Z y))
    let Y₀ := pushT C (fun y => vi (Z y))
    ∀ᶠ y in 𝓝 (C.c x), (X₀ y).2 = horizontalSymbol C A D y (X₀ y).1 ∧
      (Y₀ y).2 = horizontalSymbol C A D y (Y₀ y).1 := by
  have hd : Tendsto C.c.symm (𝓝 (C.c x)) (𝓝 x) := by
    simpa only [C.c.left_inv h] using (C.invAt (C.c.map_source h)).continuousAt.tendsto
  filter_upwards [C.c.open_target.eventually_mem (C.c.map_source h),hd.eventually hZ]
    with z hz he
  have hr := he C (C.c.map_target hz)
  rw [residual_eq C A D (C.c.map_target hz),residual_eq C A D (C.c.map_target hz),
    C.c.right_inv hz] at hr
  exact ⟨sub_eq_zero.mp hr.1,sub_eq_zero.mp hr.2⟩

variable [IsManifold 𝓘(ℝ,B) ∞ S]

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
private theorem derivative_horizontal (h : x ∈ C.c.source)
    (hU : SmoothComplexAt B V (fun y => (U y).val) x)
    (v : ∀ q : X, RealT B V q) (hv : residual C A D x (v x) = 0)
    (R : B × W → W →L[ℝ] W →L[ℂ] W) :
    localDerivative (E := B × V) C A D id U R x (v x) =
      fderiv ℝ (C.components U) (C.c x) (pushT C v (C.c x)) -
      verticalPrime (fun y => horizontalSymbol C A D y (pushT C v (C.c x)).1)
        (C.c x) (C.components U (C.c x)) := by
  have he : components C id U =ᶠ[𝓝 x] C.components U ∘ C.c := by
    filter_upwards [C.c.open_source.eventually_mem h] with y hy
    exact (C.components_frame U hy).symm
  have dc := (C.chartAt h).mdifferentiableAt (by simp)
  have du := ((C.components_smooth U h hU).differentiableAt (by simp)).mdifferentiableAt
  have e := he.mfderiv_eq (I := IX) (I' := 𝓘(ℝ,W))
  rw [mfderiv_comp x du dc,mfderiv_eq_fderiv] at e
  let b : B × W := mfderiv IX IW C.c x (v x)
  have hh : (fun y => horizontalSymbol C A D y b.1) =ᶠ[𝓝 (C.c x)] horizontal C A D b.1 := by
    filter_upwards [C.c.open_target.eventually_mem (C.c.map_source h)] with z hz
    exact horizontalSymbol_eq C A D hz _
  rw [pushT_chart C h,C.components_frame U h]
  unfold localDerivative matrix coefficient
  rw [e]
  change fderiv ℝ (C.components U) (C.c x) b +
      (-verticalPrime (horizontal C A D b.1) (C.c x) (C.frame h (U x)) +
      R (C.c x) (residual C A D x (v x)) (C.frame h (U x))) =
    fderiv ℝ (C.components U) (C.c x) b -
      verticalPrime (fun y => horizontalSymbol C A D y b.1) (C.c x) (C.frame h (U x))
  rw [hv,map_zero,_root_.zero_apply,add_zero,← sub_eq_add_neg]
  unfold verticalPrime
  rw [hh.fderiv_eq]

theorem horizontal_bracket (L : Native.FiberConnection P W)
    (hZ : SmoothComplexAt B V Z x)
    (hH : ∀ᶠ y in 𝓝 x, HorizontalAt (W := W) A D y (Z y))
    (hU : SmoothComplexAt B V (fun y => (U y).val) x) :
    ∃ b : ComplexTangent B V x, IsCommutator Z (fun y => (U y).val) x b ∧
      ∀ C : ProductChart P W, ∀ h : x ∈ C.c.source,
        projectedIn C A D h b = L.complexCovariant (E := B × V) A D id U x (Z x) := by
  let C := L.chart x
  have h : x ∈ C.c.source := L.mem x
  obtain ⟨b,hb,hr,hi⟩ := commutator_chart C _ _ h hZ hU
  refine ⟨b,hb,?_⟩
  intro C' h'
  rw [projectedIn_change C' C A D h' h]
  have hs := (smooth_components C h U hU).mdifferentiableAt (by simp)
  have hq := horizontal_push C A D Z h hH
  have hv : ∀ᶠ y in 𝓝 (C.c x),
      pushT C (fun t => vr (U t).val) y = (0,C.components U y) ∧
      pushT C (fun t => vi (U t).val) y = (0,-(I • C.components U y)) := by
    filter_upwards [C.c.open_target.eventually_mem (C.c.map_source h)] with y hy
    have e := C.components_frame U (C.c.map_target hy)
    rw [C.c.right_inv hy] at e
    rw [e]
    exact vertical_push C (C.c.map_target hy) (U (C.c.symm y))
  apply (C.frame h).injective
  have hh := hH.self_of_nhds C h
  unfold projectedIn
  rw [LinearEquiv.apply_symm_apply,residual_eq C A D h,residual_eq C A D h,hr,hi]
  refine Eq.trans ?_ (L.complexCovariant_frame (E := B × V) A D id U x h
    mdifferentiableAt_id hs (Z x)).symm
  refine Eq.trans ?_ (congrArg₂ (splitC false)
    (derivative_horizontal C A D U h hU (fun t => vr (Z t)) hh.1 (L.symbol x))
    (derivative_horizontal C A D U h hU (fun t => vi (Z t)) hh.2 (L.symbol x))).symm
  exact model_horizontal_bracket (pushT_diff C h hZ.1) (pushT_diff C h hZ.2)
    ((horizontalSymbol_smooth C A D h).differentiableAt (by simp))
    ((C.components_smooth U h hU).differentiableAt (by simp))
    (hq.mono fun _ u => u.1) (hq.mono fun _ u => u.2)
    (hv.mono fun _ u => u.1) (hv.mono fun _ u => u.2)

end NonlinearBKNMorphism.Vertical.Native
