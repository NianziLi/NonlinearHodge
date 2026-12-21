import NonlinearBKNMorphism.Geometry.Vertical.DolbeaultLaws

/-!
# Smoothness of the canonical Dolbeault derivative

The correction of the ordinary antiholomorphic derivative is obtained
by evaluating the derivative of the smooth quotient symbol on one
vertical vector and the base projection of the input direction.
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
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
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
open Complex Graphs Subfibrations

local instance smoothBaseDolbeault : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

variable (D : QuotientDbar P) {x : X} (A : (q : X) → antiPlane P D q) (U : (q : X) → P.T10 q)



omit [FiniteDimensional ℂ B] [FiniteDimensional ℝ V] [T2Space X] [SecondCountableTopology X]
    [IsManifold 𝓘(ℝ,B × V) ∞ X] in
private theorem smooth_split (p : Bool) {f g : X → V}
    (hf : ContMDiffAt IX 𝓘(ℝ,V) ∞ f x) (hg : ContMDiffAt IX 𝓘(ℝ,V) ∞ g x) :
    ContMDiffAt IX 𝓘(ℝ,V) ∞ (fun y => splitC p (f y) (g y)) x := by
  let J := ContinuousLinearMap.lsmul ℝ ℂ (E := V) I
  let T := ContinuousLinearMap.lsmul ℝ ℂ (E := V) ((2:ℂ)⁻¹)
  have hi := (contMDiffAt_iff_contDiffAt.mpr J.contDiff.contDiffAt).comp x hg
  cases p
  · exact (contMDiffAt_iff_contDiffAt.mpr T.contDiff.contDiffAt).comp x (hf.add hi)
  · exact (contMDiffAt_iff_contDiffAt.mpr T.contDiff.contDiffAt).comp x (hf.sub hi)

private theorem smooth_correction (C : ProductChart P V) (h : x ∈ C.c.source)
    (hA : SmoothComplexAt B V (fun y => (A y).val) x)
    (hU : SmoothComplexAt B V (fun y => (U y).val) x) :
    ContMDiffAt IX 𝓘(ℝ,V) ∞
      (fun y => correction D C (A y) (components C id U y)) x := by
  let w := components C id U
  have dw := smooth_components C h U hU
  let G := antiSymbol C D
  have dG := (contMDiffAt_iff_contDiffAt.mpr
    ((antiSymbol_smooth C D h).fderiv_right (m := ∞) (by simp))).comp x (C.chartAt h)
  let b (q : X) := baseSlot C q (vr (A q).val)
  have db : ContMDiffAt IX IB ∞ b x :=
    (contMDiffAt_iff_contDiffAt.mpr (ContinuousLinearMap.fst ℝ B V).contDiff.contDiffAt).comp x
      (tangent_eval (C.chartAt h) hA.1)
  have ev (f : X → V) (df : ContMDiffAt IX 𝓘(ℝ,V) ∞ f x) :
      ContMDiffAt IX 𝓘(ℝ,V) ∞
        (fun y => fderiv ℝ (fun z => G z (b y)) (C.c y) (0,f y)) x := by
    have hz : ContMDiffAt IX IB ∞ (fun _ => (0:B)) x := contMDiffAt_const
    apply ((dG.clm_apply (hz.prodMk_space df)).clm_apply db).congr_of_eventuallyEq
    filter_upwards [C.c.open_source.eventually_mem h] with y hy
    have hd : DifferentiableAt ℝ G (C.c y) :=
      (antiSymbol_smooth C D hy).differentiableAt (by simp)
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const (b y) (C.c y))).fderiv]
    simp [G]
  let J := ContinuousLinearMap.lsmul ℝ ℂ (E := V) I
  exact smooth_split true (ev w dw)
    (ev (J ∘ w) ((contMDiffAt_iff_contDiffAt.mpr J.contDiff.contDiffAt).comp x dw))

theorem verticalDbar_smooth
    (hA : SmoothComplexAt B V (fun y => (A y).val) x)
    (hU : ∀ᶠ t in 𝓝 x, SmoothComplexAt B V (fun y => (U y).val) t) :
    SmoothComplexAt B V (fun y => (verticalDbar D U y (A y)).val) x := by
  obtain ⟨C,h⟩ := product_at P x
  apply smooth_of_components C h (fun y => verticalDbar D U y (A y))
  have dw := smooth_components C h U hU.self_of_nhds
  have hr := tangent_eval dw hA.1
  have hi := tangent_eval dw hA.2
  have hm := smooth_correction D A U C h hA hU.self_of_nhds
  apply ((smooth_split false hr hi).sub hm).congr_of_eventuallyEq
  filter_upwards [C.c.open_source.eventually_mem h,hU] with y hy hUy
  exact (verticalDbar_chart D U C hy hUy (A y)).trans (canonical_reader D U C hy (A y))

end NonlinearBKNMorphism.Vertical.Native
