import NonlinearBKNMorphism.Geometry.Vertical.OperatorSmooth
import NonlinearBKNMorphism.Geometry.Linearization.FiberConnection

/-!
# Smooth ambient fields and local extensions

Reading real and imaginary components in product frames recovers
the original tangent-section regularity. In particular every vertical
field along a section has an actual smooth local extension, and its
covariant derivative agrees with that of any such extension.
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
open NonlinearHodge.PaperGeometry.LocalDolbeault
open Complex

universe m n
variable {E : Type m} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type n} [TopologicalSpace M] [ChartedSpace E M]
    (C : ProductChart P W) (A : AlmostConnection P) (D : QuotientDbar P)
    (f : M → X) (σ : ∀ s, P.T10 (f s)) {s : M}

local notation "IE" => 𝓘(ℝ,E)


variable {x : X}

omit [IsScalarTower ℝ ℂ W] in
theorem tangent_smooth (hx : x ∈ C.c.source) (Z : (q : X) → RealT B V q) (w : X → B × W)
    (hw : ∀ q, q ∈ C.c.source → mfderiv IX IW C.c q (Z q) = w q)
    (hs : ContMDiffAt IX IW ∞ w x) :
    SmoothTangentAt B V Z x := by
  let c := chartAt (B × V) x
  have hc : ContMDiffAt IX IX ∞ c x := contMDiffAt_extChartAt
  have hc' : x ∈ c.source := mem_chart_source _ _
  have df : ContDiffAt ℝ ∞ (c ∘ C.c.symm) (C.c x) :=
    contMDiffAt_iff_contDiffAt.mp (hc.comp_of_eq (C.invAt (C.c.map_source hx)) (C.c.left_inv hx))
  have dd : ContMDiffAt IW 𝓘(ℝ,(B × W) →L[ℝ] B × V) ∞
      (fderiv ℝ (c ∘ C.c.symm)) (C.c x) :=
    contMDiffAt_iff_contDiffAt.mpr (df.fderiv_right (m := ∞) (by simp))
  apply ((dd.comp x (C.chartAt hx)).clm_apply hs).congr_of_eventuallyEq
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

theorem smooth_of_components (hx : x ∈ C.c.source) (U : ∀ y, P.T10 y)
    (hu : ContMDiffAt IX 𝓘(ℝ,W) ∞ (components C id U) x) :
    SmoothComplexAt B V (fun y => (U y).val) x := by
  let a := components C id U
  have he (y : X) (hy : y ∈ C.c.source) : C.constant (a y) y = U y := by
    rw [C.constant_eq hy]
    exact LinearEquiv.symm_apply_apply _ _
  let J := ((-I) • ContinuousLinearMap.id ℂ W).restrictScalars ℝ
  have dJ : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ J (a x) := contMDiffAt_iff_contDiffAt.mpr J.contDiff.contDiffAt
  constructor
  · apply tangent_smooth C hx _ (fun y => (0,a y)) _ (contMDiffAt_const.prodMk_space hu)
    intro y hy
    have h := (C.push_constant hy (a y)).1
    rw [he y hy] at h
    exact h
  · apply tangent_smooth C hx _ (fun y => (0,J (a y))) _
      (contMDiffAt_const.prodMk_space (dJ.comp x hu))
    intro y hy
    have h := (C.push_constant hy (a y)).2
    rw [he y hy] at h
    simpa [J] using h

theorem smooth_components (hx : x ∈ C.c.source) (U : ∀ y, P.T10 y)
    (hu : SmoothComplexAt B V (fun y => (U y).val) x) :
    ContMDiffAt IX 𝓘(ℝ,W) ∞ (components C id U) x := by
  apply ((contMDiffAt_iff_contDiffAt.mpr (C.components_smooth U hx hu)).comp x
    (C.chartAt hx)).congr_of_eventuallyEq
  filter_upwards [C.c.open_source.eventually_mem hx] with y hy
  exact (C.components_frame U hy).symm

variable (L : Native.FiberConnection P W)

theorem section_extension (u : SmoothSection B V P.f)
    (Z : ∀ s, P.T10 (u.map s)) (s : S)
    (hZ : ContMDiffAt IB 𝓘(ℝ,W) ∞ (components (L.chart (u.map s)) u.map Z) s) :
    ∃ U : ∀ x, P.T10 x, SmoothComplexAt B V (fun y => (U y).val) (u.map s) ∧
      (∀ᶠ t in 𝓝 s, Z t = U (u.map t)) ∧
      ∀ b : B, L.covariant A D u.map Z s b =
        L.covariant (E := B × V) A D id U (u.map s) (du u s b) := by
  let C := L.chart (u.map s)
  let a := components C u.map Z
  let U := fun x => C.constant (a (P.f x)) x
  have h := L.mem (u.map s)
  have he : ∀ᶠ t in 𝓝 s, Z t = U (u.map t) := by
    filter_upwards [(u.smooth s).continuousAt.eventually (C.c.open_source.eventually_mem h)] with t ht
    unfold U
    rw [u.right,C.constant_eq ht]
    exact (LinearEquiv.symm_apply_apply (C.frame ht) (Z t)).symm
  have hu : ContMDiffAt IX 𝓘(ℝ,W) ∞ (components C id U) (u.map s) := by
    apply (hZ.comp_of_eq (P.smooth (u.map s)) (u.right s)).congr_of_eventuallyEq
    filter_upwards [C.c.open_source.eventually_mem h] with y hy
    exact C.frame_constant hy _
  exact ⟨U,smooth_of_components C h U hu,he,L.pullback A D u.map Z
    ((u.smooth s).mdifferentiableAt (by simp)) U he (hu.mdifferentiableAt (by simp))⟩


variable [IsManifold 𝓘(ℝ,B) ∞ S] [FiniteDimensional ℝ W]

/-- The descended operator maps smooth real directions and smooth
vertical fields to smooth vertical fields in the original tangent model. -/
theorem ambient_smooth (hL : L.Smooth) (Z : ∀ y, P.T10 y)
    (hZ : ∀ᶠ t in 𝓝 x, SmoothComplexAt B V (fun y => (Z y).val) t)
    (v : ∀ y, RealT B V y) (hv : SmoothTangentAt B V v x) :
    SmoothComplexAt B V
      (fun y => (L.covariant (E := B × V) A D id Z y (v y)).val) x := by
  let C := L.chart x
  have hs : ∀ᶠ t in 𝓝 x, ContMDiffAt IX 𝓘(ℝ,W) ∞ (components C id Z) t := by
    filter_upwards [hZ,C.c.open_source.eventually_mem (L.mem x)] with t ht ht'
    exact smooth_components C ht' Z ht
  apply smooth_of_components C (L.mem x) (fun y => L.covariant (E := B × V) A D id Z y (v y))
  exact L.covariant_smooth (E := B × V) A D id Z (s := x) hL x (L.mem x)
    (Eventually.of_forall fun _ => contMDiffAt_id) hs (v := fun y => v y) hv

end NonlinearBKNMorphism.Vertical.Native
