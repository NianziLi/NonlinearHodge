import NonlinearBKNMorphism.Examples.Subfibrations.HiggsDegreeObstruction
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Densities for the scalar equations of Example 4.22

The Laplacian, the two curvature terms and the squared norm of the arrow
transform by the real Jacobian of the holomorphic coordinate change.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

open Filter Complex InnerProductSpace Laplacian Subfibrations Arrow
open scoped Topology ContDiff ComplexConjugate

section Calculus

theorem laplacian_levi {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) :
    Δ f z = levi f z ![1,I] := by
  have h := levi_diag hf 1
  simp only [smul_eq_mul,mul_one] at h
  rw [h,laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem laplacian_plane {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) (v : ℂ) :
    levi f z ![v,I • v] = normSq v * Δ f z := by
  let L := fderiv ℝ (fderiv ℝ f) z
  have e : v = v.re • (1 : ℂ) + v.im • I := by simp [Complex.real_smul]
  have r : I • v = (-v.im) • (1 : ℂ) + v.re • I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  rw [levi_diag hf,laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  change L v v + L (I • v) (I • v) = normSq v * (L 1 1 + L I I)
  rw [r]
  conv_lhs => lhs; rw [e]
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    normSq_apply]
  ring

theorem laplacian_hol {g : ℂ → ℂ} {f : ℂ → ℝ} {z : ℂ} (hg : AnalyticAt ℂ g z)
    (hf : ContDiffAt ℝ ∞ f (g z)) :
    Δ (f ∘ g) z = normSq (deriv g z) * Δ f (g z) := by
  have hc := hg.contDiffAt (n := ∞)
  have hr := hg.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [laplacian_levi (hf.comp z (hc.restrict_scalars ℝ)),levi_pull hf hc,hr.fderiv,
    ← laplacian_plane hf, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> simp

end Calculus

variable {S ι : Type*} [TopologicalSpace S] {E : Bundle S ι}
    {a b : ι → ℂ → ℂ} {k : Fin 2} {x : S} {i j : ι}

structure Density (E : Bundle S ι) (F : ι → ℂ → ℝ) : Prop where
  smooth : ∀ i z, z ∈ (E.e i).target → ContDiffAt ℝ ∞ (F i) z
  change : ∀ i j x, x ∈ (E.e i).source → x ∈ (E.e j).source →
    F i (E.e i x) = normSq (E.jac i j x) * F j (E.e j x)

theorem Arrow.LineMetric.scale (ha : LineMetric E k a) (hi : x ∈ (E.e i).source)
    (hj : x ∈ (E.e j).source) :
    (a i (E.e i x)).re = normSq (E.g i j x k k) * (a j (E.e j x)).re := by
  rw [ha.change _ _ _ hi hj,mul_assoc,mul_left_comm,mul_comm (conj _),Complex.mul_conj,
    Complex.mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,mul_comm]

theorem Arrow.density_weight (u : E.Arrow) (h : E.Split) (ha : LineMetric E 0 a)
    (hb : LineMetric E 1 b) : E.Density (u.weight a b) where
  smooth i z hz := by
    have hr := (u.hol _ _ hz).contDiffAt (n := ∞) |>.restrict_scalars ℝ
    have hs := reCLM.contDiff.contDiffAt.comp z hr
    have ht := imCLM.contDiff.contDiffAt.comp z hr
    exact (((hs.mul hs).add (ht.mul ht)).mul
      (reCLM.contDiff.contDiffAt.comp z (ha.smooth _ _ hz))).div
      (reCLM.contDiff.contDiffAt.comp z (hb.smooth _ _ hz)) (hb.positive _ _ hz).ne'
  change i j x hi hj := by
    have hv := congrArg normSq (u.change _ _ x hi hj)
    simp only [map_mul] at hv
    have hd := (normSq_pos.mpr (h.nonzero hi hj 1)).ne'
    have he := (hb.positive _ _ ((E.e j).map_source hj)).ne'
    rw [weight,weight,ha.scale hi hj,hb.scale hi hj]
    field_simp
    linear_combination (a j (E.e j x)).re * hv

def logMetric (a : ι → ℂ → ℂ) (i : ι) (z : ℂ) : ℝ := Real.log (a i z).re
def curv (a : ι → ℂ → ℂ) (i : ι) (z : ℂ) : ℝ := (curvature (a i) z).re

theorem Arrow.LineMetric.log_smooth (ha : LineMetric E k a) {z : ℂ}
    (hz : z ∈ (E.e i).target) : ContDiffAt ℝ ∞ (logMetric a i) z :=
  (reCLM.contDiff.contDiffAt.comp z (ha.smooth _ _ hz)).log (ha.positive _ _ hz).ne'

theorem Arrow.LineMetric.curv_eq (ha : LineMetric E k a) {z : ℂ}
    (hz : z ∈ (E.e i).target) : curv a i z = -(Δ (logMetric a i) z) / 4 := by
  rw [laplacian_levi (ha.log_smooth hz)]
  exact Centers.curvature_line (((E.e i).open_target.eventually_mem hz).mono fun w hw =>
    ⟨ha.smooth _ w hw,ha.positive _ w hw,ha.real _ w hw⟩)

theorem Arrow.LineMetric.density_curv (ha : LineMetric E k a) (h : E.Split) :
    E.Density (curv a) where
  smooth i z hz := by
    have hd := levi_smooth (ha.log_smooth hz)
    have he : ContDiffAt ℝ ∞ (fun w => -levi (logMetric a i) w ![1,I] / 4) z :=
      ((ContinuousAlternatingMap.apply ℝ ℂ ℝ ![1,I]).contDiff.contDiffAt.comp z hd).neg.div_const _
    exact he.congr_of_eventuallyEq (((E.e i).open_target.eventually_mem hz).mono fun w hw =>
      (ha.curv_eq hw).trans (by rw [laplacian_levi (ha.log_smooth hw)]))
  change i j x hi hj := by
    let p := E.e j ∘ (E.e i).symm
    let g := fun z => E.g i j ((E.e i).symm z) k k
    let z := E.e i x
    have hp : p z = E.e j x := by simp only [p,z,Function.comp_apply,(E.e i).left_inv hi]
    have hg : HarmonicAt (fun w => Real.log ‖g w‖) z :=
      (E.hol i j _ hi hj k k).harmonicAt_log_norm (by
        rw [(E.e i).left_inv hi]; exact h.nonzero hi hj k)
    have hv : HarmonicAt ((fun w => Real.log ‖g w‖) + (fun w => Real.log ‖g w‖)) z := hg.add hg
    have hr : AnalyticAt ℂ p z := E.analytic _ _ _ hi hj
    have ht : ContDiffAt ℝ ∞ (logMetric a j) (p z) := by
      rw [hp]; exact ha.log_smooth ((E.e j).map_source hj)
    have hf : ContDiffAt ℝ ∞ (logMetric a j ∘ p) z :=
      ht.comp z (hr.contDiffAt.restrict_scalars ℝ)
    have id : logMetric a i =ᶠ[𝓝 z]
        ((fun w => Real.log ‖g w‖) + (fun w => Real.log ‖g w‖)) + (logMetric a j ∘ p) := by
      have tend : Tendsto (E.e i).symm (𝓝 z) (𝓝 x) := by
        simpa only [(E.e i).left_inv hi] using
          ((E.e i).continuousAt_symm ((E.e i).map_source hi)).tendsto
      filter_upwards [(E.e i).open_target.mem_nhds ((E.e i).map_source hi),
        tend.eventually ((E.e j).open_source.eventually_mem hj)] with w hw hw'
      have he := ha.scale ((E.e i).map_target hw) hw'
      rw [(E.e i).right_inv hw] at he
      simp only [logMetric,he,Pi.add_apply,Function.comp_apply,p,g]
      rw [Real.log_mul (normSq_pos.mpr (h.nonzero ((E.e i).map_target hw) hw' k)).ne'
        (ha.positive _ _ ((E.e j).map_source hw')).ne',← Complex.sq_norm,
        Real.log_pow,Nat.cast_ofNat,two_mul]
    have ht' := laplacian_hol hr ht
    rw [hp] at ht'
    rw [ha.curv_eq ((E.e i).map_source hi),ha.curv_eq ((E.e j).map_source hj),
      (laplacian_congr_nhds id).eq_of_nhds,hv.1.laplacian_add (hf.of_le (by simp)),
      hv.2.eq_of_nhds,Pi.zero_apply,zero_add,ht']
    change -(normSq (E.jac i j x) * _) / 4 = _
    ring

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle
