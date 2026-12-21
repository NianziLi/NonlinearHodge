import NonlinearBKNMorphism.Geometry.Linearization.FiberBracket
import NonlinearBKNMorphism.Geometry.Vertical.RealChange

/-!
# The real horizontal lift in arbitrary product charts

The two given quotient splittings determine the real lift. Their
fiber components transform by the tangent map, with no holomorphicity
assumption on either splitting. Only the charts are fiberwise holomorphic.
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


variable (C C' : ProductChart P W) (A : AlmostConnection P) (D : QuotientDbar P) {x : X}

/-- Both types of the given splitting, evaluated on a real base direction. -/
def horizontal (b : B) (y : B × W) := C.field A D true b y + C.field A D false b y

section
variable [IsManifold 𝓘(ℝ,B) ∞ S]

theorem field_smooth (hs : x ∈ C.c.source) (p : Bool) (b : B) :
    ContDiffAt ℝ ∞ (C.field A D p b) (C.c x) := by
  let a := fun y => baseD C.d.symm (C.d (P.f y)) b
  have h₁ : ContMDiffAt IX IB ∞ (fun y => chartVector ℂ B (P.f x) (P.f y) (a y))
      x := by
    apply smooth_base_input (e := C.d.symm) (d := C.d) _ _ _ _ b
    · exact C.baseAt ((C.over x hs).1)
    · exact C.invBaseAt (C.d.map_source ((C.over x hs).1))
    · filter_upwards [C.d.open_source.mem_nhds ((C.over x hs).1)] with y hy
      exact C.d.left_inv hy
    · filter_upwards [C.d.open_source.mem_nhds ((C.over x hs).1)] with y hy
      exact (C.invBaseAt (C.d.map_source hy)).mdifferentiableAt (by simp)
  have hcr : ∀ᶠ x in 𝓝 x, VerticalCR P C.g x := by
    filter_upwards [C.c.open_source.mem_nhds hs] with x hx
    exact C.cr x hx
  have h₂ := smooth_read A D (a := a) h₁ (C.fiberAt hs) hcr p
  have h₃ := h₂.comp_of_eq (C.invAt (C.c.map_source hs)) (C.c.left_inv hs)
  apply (contMDiffAt_iff_contDiffAt.mp h₃).congr_of_eventuallyEq
  filter_upwards [C.c.open_target.mem_nhds (C.c.map_source hs)] with y hy
  have hv := (C.over _ (C.c.map_target hy)).2
  rw [C.c.right_inv hy] at hv
  unfold ProductChart.field Linearization.coefficient
  rw [Function.comp_apply]
  unfold a
  rw [← hv]

theorem horizontal_smooth (hs : x ∈ C.c.source) (b : B) :
    ContDiffAt ℝ ∞ (horizontal C A D b) (C.c x) :=
  (field_smooth C A D hs true b).add (field_smooth C A D hs false b)

end

abbrev exchange (y : B × W) : B × W :=
  (C.baseTransition C' y.1,C.transition C' y)

omit [IsScalarTower ℝ ℂ W] in
theorem exchange_chart (hx : x ∈ C.c.source) (hx' : x ∈ C'.c.source) :
    exchange C C' (C.c x) = C'.c x := by
  unfold exchange ProductChart.baseTransition ProductChart.transition
  rw [(C.over x hx).2,C.d.left_inv (C.over x hx).1,C.c.left_inv hx,← (C'.over x hx').2]

omit [IsScalarTower ℝ ℂ W] in
theorem base_hol (hx : x ∈ C.c.source) (hx' : x ∈ C'.c.source) :
    DifferentiableAt ℂ (C.baseTransition C') (C.c x).1 := by
  rw [(C.over x hx).2]
  exact mdifferentiableAt_iff_differentiableAt.mp
    (((C'.base_hol (C'.over x hx').1).comp_of_eq
      (C.inv_hol (C.d.map_source (C.over x hx).1))
      (C.d.left_inv (C.over x hx).1)).mdifferentiableAt two_ne_zero)

omit [IsScalarTower ℝ ℂ W] in
theorem base_direction (hx : x ∈ C.c.source) (hx' : x ∈ C'.c.source) (b : B) :
    baseD C'.d.symm (C.baseTransition C' (C.c x).1)
      (fderiv ℂ (C.baseTransition C') (C.c x).1 b) = baseD C.d.symm (C.c x).1 b := by
  have ht : (C.c x).1 ∈ C.d.target := by
    rw [(C.over x hx).2]
    exact C.d.map_source (C.over x hx).1
  have hu : C.d.symm (C.c x).1 ∈ C'.d.source := by
    rw [(C.over x hx).2,C.d.left_inv (C.over x hx).1]
    exact (C'.over x hx').1
  have he : C'.d.symm ∘ C.baseTransition C' =ᶠ[𝓝 (C.c x).1] C.d.symm := by
    filter_upwards [(C.invBaseAt ht).continuousAt.eventually (C'.d.open_source.mem_nhds hu)]
      with t ht'
    exact C'.d.left_inv ht'
  have hr := (base_hol C C' hx hx').hasFDerivAt.restrictScalars ℝ
  have de := he.mfderiv_eq (I := IB) (I' := IB)
  have dt : MDifferentiableAt IB IB C'.d.symm (C.baseTransition C' (C.c x).1) :=
    (C'.invBaseAt (C'.d.map_source hu)).mdifferentiableAt (by simp)
  rw [mfderiv_comp _ dt hr.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv,hr.fderiv] at de
  exact DFunLike.congr_fun de b

omit [IsScalarTower ℝ ℂ W] in
theorem exchange_derivative (hx : x ∈ C.c.source) (hx' : x ∈ C'.c.source) :
    HasFDerivAt (exchange C C')
      ((((fderiv ℂ (C.baseTransition C') (C.c x).1).restrictScalars ℝ).comp
        (ContinuousLinearMap.fst ℝ B W)).prod (fderiv ℝ (C.transition C') (C.c x))) (C.c x) :=
  (((base_hol C C' hx hx').hasFDerivAt.restrictScalars ℝ).comp (C.c x)
    (ContinuousLinearMap.fst ℝ B W).hasFDerivAt).prodMk
    ((C.transition_smooth C' hx hx').differentiableAt (by simp)).hasFDerivAt

theorem horizontal_change (hx : x ∈ C.c.source) (hx' : x ∈ C'.c.source) (b : B) :
    ∀ᶠ w in 𝓝 (C.c x).2,
      horizontal C' A D (fderiv ℂ (C.baseTransition C') (C.c x).1 b)
        (exchange C C' ((C.c x).1,w)) =
      fderiv ℝ (C.transition C') ((C.c x).1,w) (b,horizontal C A D b ((C.c x).1,w)) := by
  let τ := C.baseTransition C'
  let K := C.transition C'
  let y := C.c x
  have hy := C.c.map_source hx
  have hy' : C.c.symm y ∈ C'.c.source := by unfold y; rwa [C.c.left_inv hx]
  have dv : ContinuousAt (fun z => (y.1,z)) y.2 := continuousAt_const.prodMk continuousAt_id
  have e : ∀ᶠ z in 𝓝 y.2,
      Curved.FiberChange P C.d C.d.symm C.g C'.g K y.1 z (C.c.symm (y.1,z)) ∧
      C'.c.symm (τ y.1,K (y.1,z)) = C.c.symm (y.1,z) := by
    filter_upwards [dv.eventually (C.c.open_target.mem_nhds hy),
      dv.eventually ((C.invAt hy).continuousAt.eventually (C'.c.open_source.mem_nhds hy'))] with z hz hz'
    exact C.fiber_change C' hz hz'
  have h (p : Bool) : Related K (C.field A D p b)
      (C'.field A D p (fderiv ℂ τ y.1 b)) p b y.1 (τ y.1) y.2 :=
    Curved.FiberChange.related A D e p b (base_direction C C' hx hx' b)
  filter_upwards [h true,h false,e] with w h₁ h₂ hw
  unfold horizontal exchange
  rw [h₁,h₂,add_add_add_comm,← map_add,← vertical_eq hw.1.rel]
  have hp : basePart K true b y.1 w + basePart K false b y.1 w =
      fderiv ℝ K (y.1,w) (b,0) := by
    unfold basePart splitC
    simp only [NzLean.ComplexGeometry.AssociatedBundle.coeff10,
      NzLean.ComplexGeometry.AssociatedBundle.coeff01, ↓reduceIte,Bool.false_eq_true]
    rw [← smul_add,sub_add_add_cancel,← two_smul ℂ,inv_smul_smul₀ (by norm_num)]
  rw [hp,← map_add]
  simp only [Prod.mk_add_mk,add_zero,zero_add]
  rfl

/-- The local connection matrix in any adapted chart. -/
def matrix (L : B × W → W →L[ℝ] W →L[ℂ] W) (x : X) (Z : B × W) (a : W) :=
  coefficient L (horizontal C A D Z.1) (C.c x) Z a

variable [IsManifold 𝓘(ℝ,B) ∞ S]

theorem matrix_change (hx : x ∈ C.c.source) (hx' : x ∈ C'.c.source)
    {L L' : B × W → W →L[ℝ] W →L[ℂ] W}
    (hl : FiberChange (C.transition C') L L' (C.c x) (C'.c x)) (Z : B × W) (a : W) :
    fderiv ℝ (fderiv ℝ (C.transition C')) (C.c x) Z (0,a) +
        matrix C' A D L' x (fderiv ℝ (exchange C C') (C.c x) Z)
          (verticalD (C.transition C') (C.c x) a) =
      verticalD (C.transition C') (C.c x) (matrix C A D L x Z a) := by
  have hd := exchange_derivative C C' hx hx'
  have hr := C.transition_near C' hx hx'
  have hv (b : W) : fderiv ℝ (exchange C C') (C.c x) (0,b) =
      (0,verticalD (C.transition C') (C.c x) b) := by
    rw [hd.fderiv]
    exact Prod.ext (map_zero (fderiv ℂ (C.baseTransition C') (C.c x).1))
      (vertical_eq hr.self_of_nhds b)
  have hs : (fderiv ℝ (exchange C C') (C.c x) Z).2 =
      fderiv ℝ (C.transition C') (C.c x) Z := by rw [hd.fderiv]; rfl
  have h₁ : (fderiv ℝ (exchange C C') (C.c x) Z).1 =
      fderiv ℂ (C.baseTransition C') (C.c x).1 Z.1 := by rw [hd.fderiv]; rfl
  unfold matrix
  rw [← exchange_chart C C' hx hx'] at hl ⊢
  refine coefficient_change ((C.transition_smooth C' hx hx').of_le (by simp)) hr
    hd.differentiableAt hv ((horizontal_smooth C A D hx _).differentiableAt (by simp))
    ?_ Z ?_ hs hl a
  · rw [exchange_chart C C' hx hx']
    exact (horizontal_smooth C' A D hx' _).differentiableAt (by simp)
  · rw [h₁]
    exact horizontal_change C C' A D hx hx' Z.1

end NonlinearBKNMorphism.Vertical.Native
