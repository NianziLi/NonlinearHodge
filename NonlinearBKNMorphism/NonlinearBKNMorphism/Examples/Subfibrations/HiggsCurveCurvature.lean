import NonlinearBKNMorphism.Examples.Subfibrations.HiggsCurveDegree
import NonlinearBKNMorphism.Examples.Subfibrations.HiggsComparisonLocal
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Chern degree and the normalized curvature of the line equation

For a positive scalar metric the coefficient −∂̄(h⁻¹ ∂h) is real.
In complex dimension one division by the base area density gives
π times the contraction of the first Chern form.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Centers

open Filter Set Matrix Complex Bochner Coupling.Global Subfibrations Arrow MeasureTheory
open scoped Topology ComplexConjugate ContDiff Manifold

section Local
open Vanishing

private theorem line_deriv (x v : ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => x + r • v) v t := by
  simpa using! ((hasDerivAt_id' t).smul_const v).const_add x

private theorem second_eq {φ : ℂ → ℝ} {x : ℂ} (hφ : ContDiffAt ℝ 2 φ x) (v : ℂ) :
    Vanishing.second φ x v = fderiv ℝ (fderiv ℝ φ) x v v := by
  have ht : Tendsto (fun r : ℝ => x + r • v) (𝓝 0) (𝓝 x) := by
    simpa [ContinuousAt] using (line_deriv x v 0).continuousAt
  have h : deriv (fun r : ℝ => φ (x + r • v)) =ᶠ[𝓝 0]
      fun t => fderiv ℝ φ (x + t • v) v := by
    filter_upwards [ht.eventually (hφ.eventually (by simp))] with t h
    exact ((h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (line_deriv x v t)).deriv
  unfold Vanishing.second
  rw [h.deriv_eq]
  have h₁ := ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv x v 0) (by simp)
  simpa [Function.comp_def] using! (h₁.clm_apply (hasDerivAt_const (0 : ℝ) v)).deriv

private theorem levi_identity {f : ℂ → ℝ} {z : ℂ} (h : ContDiffAt ℝ ∞ f z) :
    Subfibrations.levi f z ![1,I] = 2 * Vanishing.levi f z 1 := by
  have h₁ := Subfibrations.levi_diag h 1
  rw [smul_eq_mul,mul_one] at h₁
  rw [h₁,Vanishing.levi,smul_eq_mul,mul_one,
    second_eq (h.of_le (by simp)),second_eq (h.of_le (by simp))]
  ring

theorem diff_log {f : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ ∞ f z) (hp : 0 < (f z).re) :
    diff (-I) (Complex.log ∘ f) z = chernLine f z := by
  have hl : f z ∈ Complex.slitPlane := Or.inl hp
  have he := ((Complex.hasStrictFDerivAt_log_real hl).hasFDerivAt.comp z
    (h.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [chernLine,diff,he,diff]
  simp only [ContinuousLinearMap.comp_apply,_root_.smul_apply,smul_eq_mul,
    one_apply_eq_self]
  ring

theorem curvature_line {f : ℂ → ℂ} {z : ℂ}
    (h : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w ∧ 0 < (f w).re ∧ conj (f w) = f w) :
    (curvature f z).re =
      -Subfibrations.levi (fun w => Real.log (f w).re) z ![1,I] / 4 := by
  have hl : f z ∈ Complex.slitPlane := Or.inl h.self_of_nhds.2.1
  have hs : ContDiffAt ℝ ∞ (Complex.log ∘ f) z :=
    ((Complex.contDiffAt_log hl).restrict_scalars ℝ).comp z h.self_of_nhds.1
  have he : (fun w => Real.log (f w).re) =ᶠ[𝓝 z] fun w => (Complex.log (f w)).re := by
    filter_upwards [h] with w hw
    have e : ((f w).re : ℂ) = f w := by
      have hi := congrArg Complex.im hw.2.2
      rw [conj_im] at hi
      exact Complex.ext rfl (by rw [ofReal_im];linarith)
    rw [← Complex.log_ofReal_re,e]
  have hd : diff (-I) (Complex.log ∘ f) =ᶠ[𝓝 z] chernLine f :=
    h.mono fun _ hw => diff_log hw.1 hw.2.1
  have ee : diff I (diff (-I) (Complex.log ∘ f)) z = diff I (chernLine f) z :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => (L 1 + I * L I) / 2) (hd.fderiv_eq (𝕜 := ℝ))
  have r := levi_identity (reCLM.contDiff.contDiffAt.comp z hs)
  change Subfibrations.levi (fun w => (Complex.log (f w)).re) z ![1,I] =
    2 * Vanishing.levi (fun w => ((Complex.log ∘ f) w).re) z 1 at r
  rw [Comparison.levi_eq hs,ee] at r
  rw [Subfibrations.levi_congr he, r,curvature,Complex.neg_re]
  ring

theorem real_of_fixed {v : ℂ} (h : conj v = v) : (v.re : ℂ) = v := by
  have hi := congrArg Complex.im h
  rw [conj_im] at hi
  exact Complex.ext rfl (by rw [ofReal_im];linarith)

private theorem diff_I_mul {f : ℂ → ℂ} {z : ℂ} (t : ℂ) (h : ContDiffAt ℝ ∞ f z) :
    diff t (fun w => I * f w) z = I * diff t f z := by
  rw [Comparison.diff_mul t contDiffAt_const h]
  simp [diff]

theorem curvature_real {f : ℂ → ℂ} {z : ℂ}
    (h : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w ∧ 0 < (f w).re ∧ conj (f w) = f w) :
    ((curvature f z).re : ℂ) = curvature f z := by
  let F := Complex.log ∘ f
  have hf : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ F w :=
    h.mono fun w hw => ((Complex.contDiffAt_log (show f w ∈ Complex.slitPlane from
      Or.inl hw.2.1)).restrict_scalars ℝ).comp w hw.1
  have he : (fun w => (I * F w).re) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [h] with w hw
    change (I * Complex.log (f w)).re = 0
    rw [← real_of_fixed hw.2.2,← Complex.ofReal_log hw.2.1.le,I_mul_re,ofReal_im,neg_zero]
  have hd : diff (-I) (fun w => I * F w) =ᶠ[𝓝 z] fun w => I * chernLine f w := by
    filter_upwards [h,hf] with w hw hfw
    rw [diff_I_mul _ hfw,diff_log hw.1 hw.2.1]
  have ee : diff I (diff (-I) (fun w => I * F w)) z = diff I (fun w => I * chernLine f w) z :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => (L 1 + I * L I) / 2) (hd.fderiv_eq (𝕜 := ℝ))
  have hs : ContDiffAt ℝ ∞ (chernLine f) z := by
    have d := hf.self_of_nhds.fderiv_right (m := ∞) (by simp)
    have hk : ContDiffAt ℝ ∞ (diff (-I) F) z :=
      ((d.clm_apply contDiffAt_const).add
        (contDiffAt_const.mul (d.clm_apply contDiffAt_const))).div_const _
    exact hk.congr_of_eventuallyEq (h.mono fun _ hw => (diff_log hw.1 hw.2.1).symm)
  have hi : ContDiffAt ℝ ∞ (fun w => I * F w) z := contDiffAt_const.mul hf.self_of_nhds
  have hl := levi_identity (reCLM.contDiff.contDiffAt.comp z hi)
  change Subfibrations.levi (fun w => (I * F w).re) z ![1,I] =
    2 * Vanishing.levi (fun w => (I * F w).re) z 1 at hl
  rw [Subfibrations.levi_congr he,Comparison.levi_eq hi,ee,diff_I_mul _ hs,I_mul_re,
    Subfibrations.levi_apply (contDiffAt_const (c := (0 : ℝ)))] at hl
  simp at hl
  refine Complex.ext rfl ?_
  simp [curvature,hl]

end Local

variable {S ι : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ,ℂ) 1 S] {E : Bundle S ι} (c : E.Centers) (h : E.Split)
    {k : Fin 2} {a : ι → ℂ → ℂ} (ha : LineMetric E k a)

local instance curveRealNorm : IsManifold 𝓘(ℝ,ℂ) ∞ S := Graphs.realBaseSmooth ℂ S

theorem chart_curvature (s : S) :
    Real.pi * val (c.line h ha).c₁ s ![1,I] =
      (curvature (a (c.idx s)) (chartAt ℂ s s)).re := by
  let L := c.line h ha
  let z := chartAt ℂ s s
  have hz : z ∈ (E.e (c.idx s)).target := by
    rw [← c.eq_chart]
    exact (chartAt ℂ s).map_source (mem_chart_source _ _)
  have he : L.weightChart s s =ᶠ[𝓝 z] fun w => Real.log (a (c.idx s) w).re := by
    filter_upwards [(E.e (c.idx s)).open_target.mem_nhds hz] with w hw
    change Real.log (a (c.idx s) (E.e (c.idx s) ((chartAt ℂ s).symm w))).re = _
    rw [c.eq_chart, (E.e (c.idx s)).right_inv hw]
  have hs := curvature_line (f := a (c.idx s))
    (((E.e (c.idx s)).open_target.eventually_mem hz).mono fun w hw =>
      ⟨ha.smooth _ w hw,ha.positive _ w hw,ha.real _ w hw⟩)
  change Real.pi * (-(4 * Real.pi)⁻¹ * Subfibrations.levi (L.weightChart s s) z ![1,I]) = _
  rw [Subfibrations.levi_congr he, hs]
  field_simp

omit [IsManifold 𝓘(ℂ,ℂ) 1 S] in
private theorem plane (F : Subfibrations.TwoForm ℂ S) (x : S) (v : ℂ) :
    val F x ![v,I • v] = normSq v * val F x ![1,I] := by
  let L := Graphs.Hamiltonian.bilinear (val F x)
  have alt : L.IsAlt := fun w =>
    (val F x).map_eq_zero_of_eq ![w,w] (i := 0) (j := 1) rfl (by decide)
  have e : v = v.re • (1 : ℂ) + v.im • I := by simp [Complex.real_smul]
  have r : I • v = (-v.im) • (1 : ℂ) + v.re • I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  change L v (I • v) = normSq v * L 1 I
  rw [r]
  conv_lhs => lhs; rw [e]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,alt 1,alt I,
    normSq_apply]
  rw [show L I 1 = -L 1 I from (alt.neg 1 I).symm]
  ring

variable (Ω : Subfibrations.TwoForm ℂ S) (hΩ : Subfibrations.Hermitian (baseComplex ℂ S) Ω)

omit [IsManifold 𝓘(ℂ,ℂ) 1 S] in
include hΩ in
theorem area_pos (s : S) : 0 < val Ω s ![1,I] := by
  have e : 0 < val Ω s ![1,I • (1 : ℂ)] := hΩ.2.2 ⟨s, (1 : ℂ)⟩ (one_ne_zero : (1:ℂ) ≠ 0)
  simpa using e

theorem normalized_curvature (s : S) :
    c.curvatureCoefficient h ha Ω hΩ s =
      (curvature (a (c.idx s)) (chartAt ℂ s s)).re / val Ω s ![1,I] := by
  let e := unitaryFrame Ω hΩ s
  have he (i) : val Ω s ![e i,I • e i] = 1 := by
    have t := unitaryFrame_spec Ω hΩ s (.inl i) (.inl i)
    simp only [↓reduceIte] at t
    exact t
  have ht (i) : val (c.line h ha).c₁ s ![e i,I • e i] =
      val (c.line h ha).c₁ s ![1,I] / val Ω s ![1,I] := by
    have hv := he i
    rw [plane] at hv
    rw [plane,eq_div_iff (area_pos Ω hΩ s).ne',mul_right_comm,hv,one_mul]
  unfold curvatureCoefficient contraction
  rw [← c.chart_curvature h ha s]
  change Real.pi * (∑ i, val (c.line h ha).c₁ s ![e i,I • e i]) = _
  simp only [ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Module.finrank_self,
    one_smul,mul_div_assoc]

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Centers
