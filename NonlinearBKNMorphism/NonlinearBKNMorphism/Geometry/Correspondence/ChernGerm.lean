import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernPower
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernPullback
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Batteries.Tactic.OpenPrivate

/-!
# Chern curvature on holomorphic coordinate germs

We compute the pullback curvature without requiring a global map.
Rescaling the logarithm of a squared length multiplies the curvature
by the same scalar. A nonvanishing holomorphic factor does not affect it.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.Line.Atlas
open Coupling.Global Filter Subfibrations
open scoped Manifold ContDiff Topology
open private levi_multiple from NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernPower

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]

set_option maxHeartbeats 650000

/-- Local inverse images of nonzero holomorphic sections contribute
pluriharmonic terms to the log of the metric. -/
theorem levi_log_norm {q : B → ℂ} {x : B}
    (hq : ContDiffAt ℂ ∞ q x) (hne : q x ≠ 0) :
    levi (fun z => Real.log (‖q z‖ ^ 2)) x = 0 := by
  let f := fun z => q z / q x
  let g := fun r : ℂ => 2 * (r.re + Real.log ‖q x‖)
  have hf : ContDiffAt ℂ ∞ f x := hq.div_const _
  have hp : f x ∈ Complex.slitPlane := by simp [f,div_self hne,Complex.slitPlane]
  have hh : ContDiffAt ℂ ∞ (Complex.log ∘ f) x := (Complex.contDiffAt_log hp).comp x hf
  have he : (fun z => Real.log (‖q z‖ ^ 2)) =ᶠ[𝓝 x] g ∘ (Complex.log ∘ f) := by
    filter_upwards [hq.continuousAt.eventually_ne hne] with z hz
    simp only [Function.comp_apply,g,f,Complex.log_re,norm_div,Real.log_pow,
      Real.log_div (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hne),sub_add_cancel]
    norm_num
  have hg : ContDiffAt ℝ ∞ g (Complex.log (f x)) :=
    contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.add contDiffAt_const)
  have hd : fderiv ℝ g = fun _ => (2:ℝ) • Complex.reCLM := by
    funext t
    exact (((Complex.reCLM.hasFDerivAt (x := t)).add_const (Real.log ‖q x‖)).const_smul
      (2:ℝ)).fderiv
  have hz : levi g (Complex.log (f x)) = 0 := by
    apply two_ext
    intro a b
    rw [levi_apply hg,hd,fderiv_fun_const]
    simp
  rw [levi_congr he,levi_pull (g := Complex.log ∘ f) hg hh]
  exact (congrArg (fun A : ℂ [⋀^Fin 2]→L[ℝ] ℝ =>
    A.compContinuousLinearMap (fderiv ℝ (Complex.log ∘ f) x)) hz).trans rfl

/-- Equality of Levi forms under a change of frame and a tensor root. -/
theorem levi_root {q : B → ℂ} {f g : B → ℝ} {x : B}
    (hq : ContDiffAt ℂ ∞ q x) (hne : q x ≠ 0)
    (hg : ContDiffAt ℝ ∞ g x) (a : ℝ)
    (he : ∀ᶠ z in 𝓝 x, f z = a * (g z - Real.log (‖q z‖ ^ 2))) :
    levi f x = a • levi g x := by
  let k := fun z => Real.log (‖q z‖ ^ 2)
  have hk : ContDiffAt ℝ ∞ k x :=
    ((hq.restrict_scalars ℝ).norm_sq ℂ).log (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))
  have h : fderiv ℝ (g - k) =ᶠ[𝓝 x] fderiv ℝ g - fderiv ℝ k := by
    filter_upwards [(hg.of_le (m := 1) (by simp)).eventually (by simp),
      (hk.of_le (m := 1) (by simp)).eventually (by simp)] with y hy ht
    exact fderiv_sub (hy.differentiableAt one_ne_zero) (ht.differentiableAt one_ne_zero)
  have h' := (hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h'' := (hk.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have eq : f =ᶠ[𝓝 x] a • (g - k) := he
  rw [levi_congr eq,levi_multiple (f := g - k) (hg.sub hk)]
  apply congrArg (a • ·)
  apply two_ext
  intro v w
  have hz : levi k x ![v,w] = 0 := by rw [show levi k x = 0 from levi_log_norm hq hne]; rfl
  rw [levi_apply hk] at hz
  rw [levi_apply (f := g - k) (hg.sub hk),levi_apply hg,h.fderiv_eq,fderiv_sub h' h'']
  simp only [sub_apply]
  linarith

variable [FiniteDimensional ℂ B] {M : Type*} [TopologicalSpace M]
    [ChartedSpace B M] [IsManifold 𝓘(ℂ,B) 1 M] (L : Atlas B M)

local notation "J" => 𝓘(ℂ,B)
local notation "R" => 𝓘(ℝ,B)

/-- The holomorphic map need only be defined on a neighborhood. -/
theorem c₁_germ {φ : B → M} {x : B}
    (hφ : ∀ᶠ z in 𝓝 x, MDifferentiableAt J J φ z) :
    ContDiffAt ℝ ∞ (L.logWeight (φ x) ∘ φ) x ∧
    ∀ v w, -(4 * Real.pi)⁻¹ * levi (L.logWeight (φ x) ∘ φ) x ![v,w] =
      L.c₁ (φ x) ![D B B φ x v,D B B φ x w] := by
  let _ := complexAtlasSmooth B M
  let _ := realAtlasOfComplex B M
  let c := chartAt B (φ x)
  have hc : φ x ∈ c.source := mem_chart_source _ _
  have he : L.logWeight (φ x) ∘ φ =ᶠ[𝓝 x] L.weightChart (φ x) (φ x) ∘ (c ∘ φ) := by
    filter_upwards [hφ.self_of_nhds.continuousAt.eventually (c.open_source.eventually_mem hc)]
      with y hy
    change L.logWeight (φ x) (φ y) = L.logWeight (φ x) (c.symm (c (φ y)))
    rw [c.left_inv hy]
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hφ
  have hs := (holomorphic_smoothOn ho (g := φ)
    (fun _ hz => (hU hz).mdifferentiableWithinAt)).contMDiffAt (ho.mem_nhds hx)
  have hd := smoothAt_of_complex hs
  have ht : ContMDiffAt J J ∞ c (φ x) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hc)
  have hr := smoothAt_of_complex ht
  have hu : c.symm (c (φ x)) ∈ L.U (φ x) := by rw [c.left_inv hc]; exact L.center _
  have hk := L.chart_log (φ x) (c.map_source hc) hu
  have dg : ContDiffAt ℂ ∞ (c ∘ φ) x := contMDiffAt_iff_contDiffAt.mp (ht.comp x hs)
  have de (v : B) : fderiv ℝ (c ∘ φ) x v = D B B φ x v := by
    have e := mfderiv_comp x (hr.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at e
    exact (DFunLike.congr_fun e v).trans (chart_center (B := B) (φ x) (D B B φ x v))
  refine ⟨(hk.comp x (dg.restrict_scalars ℝ)).congr_of_eventuallyEq he,?_⟩
  intro v w
  rw [levi_congr he,levi_pull (g := c ∘ φ) hk dg,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have h : fderiv ℝ (c ∘ φ) x ∘ ![v,w] = ![D B B φ x v,D B B φ x w] := by
    funext i
    fin_cases i
    · exact de v
    · exact de w
  rw [h]
  rfl

end NonlinearBKNMorphism.Bochner.Line.Atlas
