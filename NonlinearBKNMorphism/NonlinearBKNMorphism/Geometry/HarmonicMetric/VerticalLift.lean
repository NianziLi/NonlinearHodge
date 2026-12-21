import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalJacobian
import NonlinearBKNMorphism.Geometry.HarmonicMetric.MetricPreservation

/-!
# Horizontal lifts in holomorphic projection coordinates

For the holomorphic vertical tangent the (0,1) coefficient vanishes.
The (1,0) coefficient therefore describes the entire real horizontal
lift. The vertical bracket condition gives holomorphicity of this
coefficient on each fiber, including off the image of any section.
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
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {D : QuotientDbar P}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner

namespace VerticalDet

variable (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)
  (hD : RealizesDbar P D) (i : X) {x : X}

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

local instance liftBase : IsManifold IB ∞ S := realBaseSmooth B S

variable (A : AlmostConnection P) (H : RealConnection B E P.f)
  (ha : InducesPartial P H A) (hd : InducesDbar P H D)
  {y : B × E}

/-- The holomorphic component of the lift of a constant coordinate vector. -/
abbrev horizontal (v : B) := (C.product hC i).field A D true v

theorem horizontal_I (hy : y ∈ (C.atPoint i).e.target) (v : B) :
    horizontal C hC i A (Complex.I • v) y = Complex.I • horizontal C hC i A v y := by
  let c := C.product hC i
  have h := c.over _ (c.c.map_target hy)
  have ht : y.1 ∈ c.d.target := by
    rw [← c.c.right_inv hy, h.2]
    exact c.d.map_source h.1
  exact (coefficient_linear A D (y := y) (k := c.c.symm) (g := c.g)
    (e := c.d.symm) (c.cr _ (c.c.map_target hy)) (c.inv_complex ht)
    true 0 v Complex.I).2

/-- Relative Cauchy–Riemann equations on the whole adapted chart. -/
theorem horizontal_regular (hA : RelativeLift A) (hy : y ∈ (C.atPoint i).e.target)
    (v : B) : ContDiffAt ℝ ∞ (horizontal C hC i A v) y ∧
      DifferentiableAt ℂ (fun z => horizontal C hC i A v (y.1,z)) y.2 := by
  let c := C.product hC i
  let x := c.c.symm y
  have hx : x ∈ c.c.source := c.c.map_target hy
  have hs := (c.over x hx).1
  let a : S → B := fun s => Linearization.baseD c.d.symm (c.d s) v
  have h₁ : ContMDiffAt IR IB ∞
      (fun q => chartVector ℂ B (P.f x) (P.f q) (a (P.f q))) x := by
    apply smooth_base_input (e := c.d.symm) (d := c.d) (c.baseAt hs)
      (c.invBaseAt (c.d.map_source hs)) _ _ v
    · filter_upwards [c.d.open_source.mem_nhds hs] with z hz using c.d.left_inv hz
    · filter_upwards [c.d.open_source.mem_nhds hs] with z hz
      exact (c.invBaseAt (c.d.map_source hz)).mdifferentiableAt (by simp)
  have hcr : ∀ᶠ q in 𝓝 x, VerticalCR P c.g q :=
    (c.c.open_source.eventually_mem hx).mono fun q hq => c.cr q hq
  have d : ContDiffAt ℝ ∞ (c.field A D true v) y := by
    have h₂ := smooth_read A D (a := a ∘ P.f) h₁ (c.fiberAt hx) hcr true
    have h₃ := h₂.comp y (c.invAt hy)
    apply (contMDiffAt_iff_contDiffAt.mp h₃).congr_of_eventuallyEq
    filter_upwards [c.c.open_target.mem_nhds hy] with z hz
    have hv := (c.over _ (c.c.map_target hz)).2
    rw [c.c.right_inv hz] at hv
    unfold ProductChart.field coefficient
    simp only [Function.comp_apply,a]
    rw [hv]
    rfl
  refine ⟨d,?_⟩
  obtain ⟨L,hL,hq⟩ := splitting_germ A D (a := a ∘ P.f) h₁ true
  have hb := hA x a L hL hq
  have hdy : c.c x = y := c.c.right_inv hy
  have dz := d.differentiableAt (by simp)
  rw [← hdy] at dz
  have hr := c.relative_of_bracket hx dz (L := L) (by
    filter_upwards [c.c.open_source.mem_nhds hx,hq] with z hz hq'
    unfold ProductChart.field coefficient
    rw [c.c.left_inv hz,(c.over z hz).2]
    exact read_same _ (P.J z) (P.square z) _ (c.cr _ hz) (L z)
      (representative P A D true z (a (P.f z)))
      ((quotient_eq_iff _ _ _).mp (hq'.trans (class_eq P A D _ _ _).symm))) hb
  rw [hdy] at hr
  exact hr.fiber

include ha hd in
theorem horizontal_read (hy : y ∈ (C.atPoint i).e.target) (v : B) :
    horizontal C hC i A v y =
      fiberComponentD B E (C.product hC i).g ((C.atPoint i).e.symm y)
        (H.lift ((C.atPoint i).e.symm y) (Linearization.baseD (C.product hC i).d.symm y.1 v)) := by
  let c := C.product hC i
  let x := c.c.symm y
  let b := Linearization.baseD c.d.symm y.1 v
  let L := fiberComponentD B E c.g x
  let R := reader L
  have e : R (cMap (H.lift x) (incl10 b)) + R (cMap (H.lift x) (incl01 b)) =
      L (H.lift x b) := by
    change (2 : ℂ)⁻¹ • (L (H.lift x b) + Complex.I • L (H.lift x (-(Complex.I • b)))) +
      (2 : ℂ)⁻¹ • (L (H.lift x b) + Complex.I • L (H.lift x (Complex.I • b))) = _
    rw [map_neg,map_neg,smul_neg,← sub_eq_add_neg,← smul_add,sub_add_add_cancel]
    exact half_complex _
  have h (Z W : ComplexTangent B E x) (he : (P.T01 x).mkQ Z = (P.T01 x).mkQ W) :
      R Z = R W :=
    read_same _ (P.J x) (P.square x) _ (c.cr _ (c.c.map_target hy)) Z W
      ((quotient_eq_iff _ _ _).mp he)
  have ht : R (representative P A D true x b) = R (cMap (H.lift x) (incl10 b)) := by
    apply h
    rw [class_eq]
    exact (ha x b).symm
  have hu : R (representative P A D false x b) = R (cMap (H.lift x) (incl01 b)) := by
    apply h
    rw [class_eq]
    exact (hd x (baseBar b)).symm
  have hz : R (representative P A D false x b) = 0 := C.canonical hC i hy v
  rw [← ht,← hu,hz,add_zero] at e
  exact e

include ha hd in
theorem horizontal_push (hy : y ∈ (C.atPoint i).e.target) (v : B) :
    (v,horizontal C hC i A v y) =
      realD (B × E) (B × E) (C.atPoint i).e ((C.atPoint i).e.symm y)
        (H.lift ((C.atPoint i).e.symm y) (Linearization.baseD (C.product hC i).d.symm y.1 v)) := by
  let c := C.product hC i
  let x := c.c.symm y
  have hx : x ∈ c.c.source := c.c.map_target hy
  have ht : c.d (P.f x) = y.1 := (c.over _ hx).2.symm.trans (congrArg Prod.fst (c.c.right_inv hy))
  let b := Linearization.baseD c.d.symm y.1 v
  apply Prod.ext
  · have h : MDifferentiableAt IR IR c.c x := (c.chartAt hx).mdifferentiableAt (by simp)
    have hb : MDifferentiableAt IB IB c.d (P.f x) := (c.baseAt (c.over _ hx).1).mdifferentiableAt
      (by simp)
    have hf : MDifferentiableAt IR IB Prod.fst (c.c x) :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
    have e : Prod.fst ∘ c.c =ᶠ[𝓝 x] c.d ∘ P.f :=
      (c.c.open_source.eventually_mem hx).mono fun z hz => (c.over z hz).2
    have de := realD_congr (D := B × E) (A := B) e
    rw [realD_comp x hf h,realD_model,hasFDerivAt_fst.fderiv,
      realD_comp x hb ((P.smooth x).mdifferentiableAt (by simp))] at de
    have ea : realD B B c.d (P.f x) b = v := by
      unfold b
      rw [← ht]
      exact Graphs.Hamiltonian.chart_inverse c.d _ (c.over _ hx).1 c.real c.invReal v
    exact ((DFunLike.congr_fun de (H.lift x b)).trans
      ((congrArg (realD B B c.d (P.f x)) (H.right x b)).trans ea)).symm
  · exact (horizontal_read C hC i A H ha hd hy v).trans (C.fiber_read hC i hx _)

include ha hd in
theorem horizontal_pull (hy : y ∈ (C.atPoint i).e.target) (v : B) :
    ∃ b : B, realD (B × E) (B × E) (C.atPoint i).e.symm y (v,horizontal C hC i A v y) =
      H.lift ((C.atPoint i).e.symm y) b := by
  let c := C.atPoint i
  have hx := c.e.map_target hy
  let b := Linearization.baseD (C.product hC i).d.symm y.1 v
  have h := realD_left_inv c.e hx ((c.forward _ hx).mdifferentiableAt one_ne_zero)
    (by rw [c.e.right_inv hy]; exact (c.inverse _ hy).mdifferentiableAt one_ne_zero)
    (H.lift (c.e.symm y) b)
  rw [c.e.right_inv hy] at h
  refine ⟨b,?_⟩
  rw [horizontal_push C hC i A H ha hd hy v]
  exact h

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
