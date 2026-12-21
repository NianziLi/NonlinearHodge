import NonlinearBKNMorphism.Geometry.HodgeVariation.LineCurvatureOperators
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
open Filter Complex
open scoped ComplexConjugate Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

namespace ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature

set_option maxHeartbeats 2400000

/-- Differentiating the real logarithm of the squared norm avoids choosing
a complex logarithm on an overlap. -/
theorem del_log_norm_sq_of_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hn : f z ≠ 0) :
    del (fun w => Real.log (‖f w‖ ^ 2)) z = deriv f z / f z := by
  have hd := Complex.ofRealCLM.hasFDerivAt.comp z
    ((hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).norm_sq.log
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)))
  have hv (v : ℂ) :
      fderiv ℝ (fun w => (Real.log (‖f w‖ ^ 2) : ℂ)) z v =
        (↑(2 * (v * deriv f z / f z).re) : ℂ) := by
    change fderiv ℝ (Complex.ofRealCLM ∘ (fun w => Real.log (‖f w‖ ^ 2))) z v = _
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, two_smul, add_apply,
      ← two_mul,smul_eq_mul]
    change (↑((‖f z‖ ^ 2)⁻¹ * (2 * ((v * deriv f z) * conj (f z)).re)) : ℂ) = _
    rw [Complex.div_re,Complex.normSq_eq_norm_sq,Complex.mul_re (v * deriv f z),
      Complex.conj_re,Complex.conj_im]
    push_cast
    ring
  unfold del delBar
  rw [hv,hv,one_mul,mul_div_assoc]
  generalize deriv f z / f z = q
  simp only [Complex.I_mul_re,map_mul,map_inv₀,map_ofNat,map_add,
    Complex.conj_I,Complex.conj_ofReal]
  push_cast
  calc
    _ = (2:ℂ)⁻¹ * (2 * (↑q.re + ↑q.im * I)) := by ring
    _ = q := by rw [Complex.re_add_im,inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem lap_log_norm_sq_of_analyticAt {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hn : f z ≠ 0) :
    lap (fun w => Real.log (‖f w‖ ^ 2)) z = 0 := by
  have he : del (fun w => Real.log (‖f w‖ ^ 2)) =ᶠ[𝓝 z]
      (deriv f / f) := by
    filter_upwards [hf.eventually_analyticAt,hf.continuousAt.eventually_ne hn] with w hw hh
    exact del_log_norm_sq_of_differentiableAt hw.differentiableAt hh
  have hd := (hf.deriv.differentiableAt.div hf.differentiableAt hn).hasDerivAt.hasFDerivAt
  unfold lap delBar
  rw [he.fderiv_eq,(hd.restrictScalars ℝ).fderiv]
  let q := deriv (fun w => deriv f w / f w) z
  change (2:ℂ)⁻¹ * (1 * q + I * (I * q)) = 0
  rw [← mul_assoc I,Complex.I_mul_I]
  ring

theorem del_log_norm_sq (a z : ℂ) (hz : z ≠ a) :
    del (fun w => Real.log (‖w - a‖ ^ 2)) z = (z-a)⁻¹ := by
  rw [del_log_norm_sq_of_differentiableAt (f := fun w => w - a)
    (differentiableAt_id.sub_const a) (sub_ne_zero.mpr hz)]
  simp

theorem lap_log_norm_sq (a z : ℂ) (hz : z ≠ a) :
    lap (fun w => Real.log (‖w - a‖ ^ 2)) z = 0 :=
  lap_log_norm_sq_of_analyticAt (f := fun w => w - a)
    (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hz)

end ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature
end
