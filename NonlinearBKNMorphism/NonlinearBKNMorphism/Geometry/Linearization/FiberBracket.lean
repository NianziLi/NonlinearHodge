import NonlinearBKNMorphism.Geometry.Linearization.AtlasOfProducts

/-!
# Testing vertical Lie brackets in adapted coordinates

The vector fields below are actual sections of the relative tangent
bundle. Their values outside the chart are immaterial. The scalar tests
use the normalized tangent action of Definition 2.1 in the first paper.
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

namespace NonlinearBKNMorphism.Linearization.Curved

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
  {A : AlmostConnection P} {D : QuotientDbar P}


local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)
local notation "IW" => 𝓘(ℝ,B × W)

variable [IsScalarTower ℝ ℂ W]

namespace ProductChart

variable (C : ProductChart P W) {x : X} {y : B × W}

/-- The vertical field whose components are the constant vector a. -/
def constant (a : W) (x : X) : P.T10 x := by
  classical
  exact if h : x ∈ C.c.source then (C.frame h).symm a else 0

theorem constant_eq (hx : x ∈ C.c.source) (a : W) :
    C.constant a x = (C.frame hx).symm a := by
  classical
  simp [constant, hx]

theorem frame_constant (hx : x ∈ C.c.source) (a : W) :
    C.frame hx (C.constant a x) = a := by
  rw [C.constant_eq hx, LinearEquiv.apply_symm_apply]

theorem constant_back (hy : y ∈ C.c.target) (a : W) :
    (C.constant a (C.c.symm y)).val =
      vec (C.back y a) (-(C.back y (Complex.I • a))) := by
  let v : verticalSpace B V P.f (C.c.symm y) := ⟨C.back y a,C.back_vertical hy a⟩
  let w : P.T10 (C.c.symm y) :=
    ⟨vec v.val ((-P.J (C.c.symm y)) v).val,(verticalGraphs P _ _).1.mpr ⟨v,rfl⟩⟩
  have he : C.constant a (C.c.symm y) = w := by
    apply (C.frame (C.c.map_target hy)).injective
    rw [C.frame_constant (C.c.map_target hy)]
    exact ((C.coordinate_graph (C.c.map_target hy) v).trans (C.back_fiber hy a)).symm
  rw [he, C.back_complex hy]
  rfl

theorem push_constant (hx : x ∈ C.c.source) (a : W) :
    mfderiv IX IW C.c x (vr (C.constant a x).val) = (0,a) ∧
    mfderiv IX IW C.c x (vi (C.constant a x).val) = (0,-(Complex.I • a)) := by
  have hy := C.c.map_source hx
  have de : C.c ∘ C.c.symm =ᶠ[𝓝 (C.c x)] id := by
    filter_upwards [C.c.open_target.mem_nhds hy] with q hq
    exact C.c.right_inv hq
  have e := de.mfderiv_eq (I := IW) (I' := IW)
  rw [mfderiv_comp _ ((C.chartAt (C.c.map_target hy)).mdifferentiableAt (by simp))
    ((C.invAt hy).mdifferentiableAt (by simp)),mfderiv_id] at e
  have ev (b : W) : mfderiv IX IW C.c (C.c.symm (C.c x)) (C.back (C.c x) b) = (0,b) :=
    DFunLike.congr_fun e (0,b)
  have both :
      mfderiv IX IW C.c (C.c.symm (C.c x)) (vr (C.constant a (C.c.symm (C.c x))).val) = (0,a) ∧
      mfderiv IX IW C.c (C.c.symm (C.c x)) (vi (C.constant a (C.c.symm (C.c x))).val) =
        (0,-(Complex.I • a)) := by
    rw [C.constant_back hy]
    refine ⟨ev a,?_⟩
    change mfderiv IX IW C.c _ (-(C.back _ _)) = _
    rw [map_neg, ev]
    exact Prod.ext (neg_zero : -(0 : B) = 0) rfl
  rwa [C.c.left_inv hx] at both

omit [IsScalarTower ℝ ℂ W] in
private theorem smooth_component (hx : x ∈ C.c.source)
    (Z : (q : X) → RealT B V q) (w : B × W)
    (hw : ∀ q, q ∈ C.c.source → mfderiv IX IW C.c q (Z q) = w) :
    SmoothTangentAt B V Z x := by
  let c := _root_.chartAt (B × V) x
  have hc : ContMDiffAt IX IX ∞ c x := contMDiffAt_extChartAt
  have hc' : x ∈ c.source := mem_chart_source _ _
  have df : ContDiffAt ℝ ∞ (c ∘ C.c.symm) (C.c x) :=
    contMDiffAt_iff_contDiffAt.mp (hc.comp_of_eq (C.invAt (C.c.map_source hx)) (C.c.left_inv hx))
  have dd : ContMDiffAt IW IX ∞ (fun q => fderiv ℝ (c ∘ C.c.symm) q w) (C.c x) :=
    contMDiffAt_iff_contDiffAt.mpr
      ((df.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := w)))
  apply (dd.comp x (C.chartAt hx)).congr_of_eventuallyEq
  filter_upwards [C.c.open_source.mem_nhds hx, c.open_source.mem_nhds hc'] with q hq hq'
  have e : c =ᶠ[𝓝 q] (c ∘ C.c.symm) ∘ C.c := by
    filter_upwards [C.c.open_source.mem_nhds hq] with z hz
    exact (congrArg c (C.c.left_inv hz)).symm
  have dh : ContMDiffAt IX IX ∞ c q :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hq')
  have dk := dh.comp_of_eq (C.invAt (C.c.map_source hq)) (C.c.left_inv hq)
  have de := e.mfderiv_eq (I := IX) (I' := IX)
  rw [mfderiv_comp _ (dk.mdifferentiableAt (by simp)) ((C.chartAt hq).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] at de
  rw [Function.comp_apply, ← hw q hq]
  exact DFunLike.congr_fun de (Z q)

theorem smooth_constant (hx : x ∈ C.c.source) (a : W) :
    SmoothComplexAt B V (fun q => (C.constant a q).val) x :=
  ⟨C.smooth_component hx _ (0,a) (fun _ h => (C.push_constant h a).1),
   C.smooth_component hx _ (0,-(Complex.I • a)) (fun _ h => (C.push_constant h a).2)⟩

def antiConstant (a : W) (q : X) : P.T01 q :=
  ⟨barV (C.constant a q).val,(P.conjugate_mem q _).mp (C.constant a q).property⟩

theorem smooth_antiConstant (hx : x ∈ C.c.source) (a : W) :
    SmoothComplexAt B V (fun q => (C.antiConstant a q).val) x := by
  refine ⟨(C.smooth_constant hx a).1, C.smooth_component hx _ (0,Complex.I • a) ?_⟩
  intro q hq
  change mfderiv IX IW C.c _ (-(vi (C.constant a q).val)) = _
  rw [map_neg, (C.push_constant hq a).2]
  exact Prod.ext (neg_zero : -(0 : B) = 0) (neg_neg _)

/-- Scalar coordinate tests of a quotient lift agree with the vector reader. -/
theorem action_test (hx : x ∈ C.c.source) (ℓ : W →L[ℂ] ℂ) (Z : ComplexTangent B V x) :
    tangentAction B V x Z (ℓ ∘ C.g) = ℓ (readCoord (fiberComponentD B V C.g x) Z) := by
  have dℓ : MDifferentiableAt 𝓘(ℝ,W) 𝓘(ℝ,ℂ) ℓ (C.g x) :=
    mdifferentiableAt_iff_differentiableAt.mpr (ℓ.restrictScalars ℝ).differentiableAt
  have h (v : RealT B V x) :
      scalarD B V (ℓ ∘ C.g) x v = ℓ (fiberComponentD B V C.g x v) := by
    unfold scalarD
    have hl : fderiv ℝ (⇑ℓ) (C.g x) = ℓ.restrictScalars ℝ :=
      (ℓ.restrictScalars ℝ).hasFDerivAt.fderiv
    rw [mfderiv_comp _ dℓ ((C.fiberAt hx).mdifferentiableAt (by simp)),mfderiv_eq_fderiv,hl]
    rfl
  simp only [tangentAction,h,readCoord,map_smul,map_add,smul_eq_mul]
  ring

theorem smooth_test (hx : x ∈ C.c.source) (ℓ : W →L[ℂ] ℂ) :
    ContMDiffAt IX 𝓘(ℝ,ℂ) ∞ (ℓ ∘ C.g) x := by
  have dℓ : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,ℂ) ∞ ℓ (C.g x) :=
    contMDiffAt_iff_contDiffAt.mpr (ℓ.restrictScalars ℝ).contDiff.contDiffAt
  exact dℓ.comp x (C.fiberAt hx)

theorem action_frame (hx : x ∈ C.c.source) (ℓ : W →L[ℂ] ℂ) (Z : P.T10 x) :
    tangentAction B V x Z.val (ℓ ∘ C.g) = ℓ (C.frame hx Z) :=
  C.action_test hx ℓ Z.val

theorem action_anti (hx : x ∈ C.c.source) (ℓ : W →L[ℂ] ℂ) (Z : P.T01 x) :
    tangentAction B V x Z.val (ℓ ∘ C.g) = 0 := by
  rw [C.action_test hx]
  obtain ⟨v,hv⟩ := (verticalGraphs P _ _).2.mp Z.property
  rw [hv]
  let L := fiberComponentD B V C.g x
  have e : L (P.J x v).val = Complex.I • L v.val := C.cr _ hx v
  change ℓ ((2 : ℂ)⁻¹ • (L v.val + Complex.I • L (P.J x v).val)) = 0
  rw [e, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero, map_zero]

omit [IsScalarTower ℝ ℂ W] in
/-- Apply the original scalar derivation after a change of variables. -/
theorem action_coord (hx : x ∈ C.c.source) {f : X → ℂ} {g : B × W → ℂ}
    (e : f =ᶠ[𝓝 x] g ∘ C.c) (d : DifferentiableAt ℝ g (C.c x))
    (Z : ComplexTangent B V x) :
    tangentAction B V x Z f =
      (fderiv ℝ g (C.c x) (mfderiv IX IW C.c x (vr Z)) +
      Complex.I * fderiv ℝ g (C.c x) (mfderiv IX IW C.c x (vi Z))) / 2 := by
  have he := e.mfderiv_eq (I := IX) (I' := 𝓘(ℝ,ℂ))
  rw [mfderiv_comp x d.mdifferentiableAt ((C.chartAt hx).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] at he
  unfold tangentAction scalarD
  rw [he]
  rfl

theorem action_constant (hx : x ∈ C.c.source) (ℓ : W →L[ℂ] ℂ) (a : W)
    (Z : ComplexTangent B V x) :
    tangentAction B V x Z
      (fieldAction B V (fun q => (C.constant a q).val) (ℓ ∘ C.g)) = 0 := by
  have e : fieldAction B V (fun q => (C.constant a q).val) (ℓ ∘ C.g) =ᶠ[𝓝 x]
      (fun _ => ℓ a) ∘ C.c := by
    filter_upwards [C.c.open_source.mem_nhds hx] with q hq
    unfold fieldAction
    rw [C.action_frame hq, C.frame_constant hq]
    rfl
  rw [C.action_coord hx e (differentiableAt_const _)]
  rw [(hasFDerivAt_const (𝕜 := ℝ) (ℓ a) (C.c x)).fderiv]
  change ((0 : ℂ) + Complex.I * 0) / 2 = 0
  simp

variable (C' : ProductChart P W)

theorem frame_change (hx : x ∈ C.c.source) (hx' : x ∈ C'.c.source) (Z : P.T10 x) :
    C'.frame hx' Z = verticalD (C.transition C') (C.c x) (C.frame hx Z) := by
  have hy := C.c.map_source hx
  have hy' : C.c.symm (C.c x) ∈ C'.c.source := by rwa [C.c.left_inv hx]
  have h := (C.fiber_change C' hy hy').1
  rw [C.c.left_inv hx] at h
  exact h.vertical Z

theorem transition_near (hx : x ∈ C.c.source) (hx' : x ∈ C'.c.source) :
    ∀ᶠ y in 𝓝 (C.c x), RelativeAt (C.transition C') y := by
  have hy := C.c.map_source hx
  have hy' : C.c.symm (C.c x) ∈ C'.c.source := by rwa [C.c.left_inv hx]
  filter_upwards [C.c.open_target.mem_nhds hy,
    (C.invAt hy).continuousAt.eventually (C'.c.open_source.mem_nhds hy')] with q hq hq'
  exact C.rel_transition C' hq hq'

omit [IsScalarTower ℝ ℂ W] in
theorem transition_smooth (hx : x ∈ C.c.source) (hx' : x ∈ C'.c.source) :
    ContDiffAt ℝ ∞ (C.transition C') (C.c x) :=
  contMDiffAt_iff_contDiffAt.mp ((C'.fiberAt hx').comp_of_eq
    (C.invAt (C.c.map_source hx)) (C.c.left_inv hx))

end ProductChart

end NonlinearBKNMorphism.Linearization.Curved
