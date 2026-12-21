import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Polar identity for the local Cauchy integral

For Banach-valued data, the angular part of the real differential
integrates to zero on every circle of positive radius. The remaining
radial integral is determined by the values at the center and at the
outer circle.
-/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault

open MeasureTheory Set Complex
open scoped ComplexConjugate ContDiff

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B]

local notation "τ" => (2 * Real.pi)

private theorem conjugate_rotation (L : ℂ →L[ℝ] B) (u : ℂ) :
    conj u • (L 1 + I • L I) = L u + I • L (I * u) := by
  let J := (I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  let A := L + I • L.comp J
  have hI : A I = -I • A 1 := by
    change L I + I • L (I * I) = -I • (L 1 + I • L (I * 1))
    rw [mul_one, I_mul_I, map_neg, smul_neg, neg_smul, smul_add, smul_smul,
      I_mul_I, neg_one_smul]
    abel
  have hu : u.re • (1 : ℂ) + u.im • I = u := by
    rw [real_smul, real_smul, mul_one, re_add_im]
  have h := congrArg A hu
  rw [map_add, map_smul, map_smul, hI,
    RCLike.real_smul_eq_coe_smul (K := ℂ) u.re (A 1),
    RCLike.real_smul_eq_coe_smul (K := ℂ) u.im (-I • A 1),
    smul_smul, ← add_smul] at h
  have h₁ : conj u = (u.re : ℂ) + (u.im : ℂ) * -I := by
    simpa only [map_add, map_mul, conj_ofReal, conj_I] using
      (congrArg (starRingEnd ℂ) (re_add_im u)).symm
  rw [h₁]
  change _ = A u
  change ((u.re : ℂ) + (u.im : ℂ) * -I) • (L 1 + I • L (I * 1)) = A u at h
  rwa [mul_one] at h

private def phase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * I)

private theorem phase_deriv (θ : ℝ) : HasDerivAt phase (I * phase θ) θ := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := ofRealCLM.hasFDerivAt.hasDerivAt
  unfold phase
  simpa only [one_mul, mul_comm (Complex.exp _) I] using (h.mul_const I).cexp

private theorem phase_cont : Continuous phase :=
  continuous_iff_continuousAt.mpr fun θ => (phase_deriv θ).continuousAt

private theorem phase_conj (θ : ℝ) : Complex.exp (-(θ : ℂ) * I) = conj (phase θ) := by
  rw [phase, ← exp_conj, map_mul, conj_ofReal, conj_I, neg_mul, mul_neg]

variable [CompleteSpace B]

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
private theorem circle_tangent_zero (a : ℂ → B) (ha : ContDiff ℝ ∞ a) (z : ℂ)
    (r : ℝ) (hr : 0 < r) :
    (∫ θ in (0 : ℝ)..τ, fderiv ℝ a (z - r • phase θ) (I * phase θ)) = 0 := by
  let c (θ : ℝ) := z - r • phase θ
  let g (θ : ℝ) := fderiv ℝ a (c θ) (I * phase θ)
  have hc : Continuous c := continuous_const.sub ((continuous_const (y := r)).smul phase_cont)
  have hg : Continuous g := ((ha.continuous_fderiv (by simp)).comp hc).clm_apply
    (continuous_const.mul phase_cont)
  have hd (θ : ℝ) : HasDerivAt (a ∘ c) ((-r) • g θ) θ := by
    have dc : HasDerivAt c (-(r • (I * phase θ))) θ :=
      ((phase_deriv θ).const_smul r).const_sub z
    have h := (ha.differentiable (by simp) (c θ)).hasFDerivAt.comp_hasDerivAt θ dc
    rw [map_neg, map_smul] at h
    rw [neg_smul]
    exact h
  have hi : IntervalIntegrable (fun θ => (-r) • g θ) volume 0 τ :=
    ((continuous_const (y := -r)).smul hg).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ) hi
  have eq : c τ = c 0 := by simp [c, phase, exp_two_pi_mul_I]
  rw [intervalIntegral.integral_smul, Function.comp_apply, Function.comp_apply, eq,
    sub_self] at he
  exact (smul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hr.ne')

private theorem circle_radial (a : ℂ → B) (ha : ContDiff ℝ ∞ a) (z : ℂ)
    (r : ℝ) (hr : 0 < r) :
    (∫ θ in (0 : ℝ)..τ, Complex.exp (-(θ : ℂ) * I) •
      (fderiv ℝ a (z - (r : ℂ) * phase θ) 1 +
        I • fderiv ℝ a (z - (r : ℂ) * phase θ) I)) =
    ∫ θ in (0 : ℝ)..τ, fderiv ℝ a (z - r • phase θ) (phase θ) := by
  let L (θ : ℝ) := fderiv ℝ a (z - r • phase θ)
  have hc : Continuous L := (ha.continuous_fderiv (by simp)).comp
    (continuous_const.sub ((continuous_const (y := r)).smul phase_cont))
  have h₁ : IntervalIntegrable (fun θ => L θ (phase θ)) volume 0 τ :=
    (hc.clm_apply phase_cont).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun θ => I • L θ (I * phase θ)) volume 0 τ :=
    ((continuous_const (y := I)).smul
      (hc.clm_apply ((continuous_const (y := I)).mul phase_cont))).intervalIntegrable _ _
  simp only [phase_conj, conjugate_rotation, ← real_smul]
  change (∫ θ in (0 : ℝ)..τ, L θ (phase θ) + I • L θ (I * phase θ)) = _
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_smul,
    show (∫ θ in (0 : ℝ)..τ, L θ (I * phase θ)) = 0 from circle_tangent_zero a ha z r hr,
    smul_zero, add_zero]

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
private theorem radial_integral (a : ℂ → B) (ha : ContDiff ℝ ∞ a)
    (hs : tsupport a ⊆ Metric.closedBall 0 2) {z : ℂ} (hz : ‖z‖ < 1) (θ : ℝ) :
    (∫ r in (0 : ℝ)..4, fderiv ℝ a (z - r • phase θ) (phase θ)) = a z := by
  let c (r : ℝ) := z - r • phase θ
  let f (r : ℝ) := fderiv ℝ a (c r) (phase θ)
  have hc : Continuous c := continuous_const.sub (continuous_id.smul continuous_const)
  have hf : Continuous f :=
    ((ha.continuous_fderiv (by simp)).comp hc).clm_apply continuous_const
  have hd (r : ℝ) : HasDerivAt (a ∘ c) (-(f r)) r := by
    have dc : HasDerivAt c (-phase θ) r := by
      simpa only [one_smul] using ((hasDerivAt_id' r).smul_const (phase θ)).const_sub z
    have h := (ha.differentiable (by simp) (c r)).hasFDerivAt.comp_hasDerivAt r dc
    rw [map_neg] at h
    exact h
  have he : a (c 4) = 0 := by
    by_contra hn
    have h := hs (subset_tsupport a hn)
    rw [Metric.mem_closedBall, dist_zero_right] at h
    have h₄ := norm_sub_norm_le ((4 : ℝ) • phase θ) z
    rw [norm_sub_rev, norm_smul, show ‖phase θ‖ = 1 from norm_exp_ofReal_mul_I θ, mul_one,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h₄
    unfold c at h
    linarith
  have h₀ : c 0 = z := by simp [c]
  have hi : IntervalIntegrable (fun r => -(f r)) volume 0 4 := hf.neg.intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) hi
  rw [intervalIntegral.integral_neg, Function.comp_apply, Function.comp_apply, he, h₀,
    zero_sub, neg_inj] at h
  exact h

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [CompleteSpace B] in
private theorem swap_polar (f : ℝ × ℝ → B) (hf : Continuous f) :
    (∫ r in (0 : ℝ)..4, ∫ θ in (0 : ℝ)..τ, f (r,θ)) =
      ∫ θ in (0 : ℝ)..τ, ∫ r in (0 : ℝ)..4, f (r,θ) := by
  have hi : Integrable f ((volume.restrict (Icc (0 : ℝ) 4)).prod
      (volume.restrict (Icc (0 : ℝ) τ))) := by
    rw [Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4),
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ τ),
    ← integral_Icc_eq_integral_Ioc]
  exact (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)

/-- The sum of the two differentiated polar integrals recovers twice
the value of the datum inside the unit disk. -/
theorem polar_derivative (a : ℂ → B) (ha : ContDiff ℝ ∞ a)
    (hs : tsupport a ⊆ Metric.closedBall 0 2) {z : ℂ} (hz : ‖z‖ < 1) :
    (Real.pi : ℝ)⁻¹ • (∫ r in (0 : ℝ)..4, ∫ θ in (0 : ℝ)..2 * Real.pi,
      Complex.exp (-(θ : ℂ) * I) •
        (fderiv ℝ a (z - (r : ℂ) * Complex.exp ((θ : ℂ) * I)) 1 +
          I • fderiv ℝ a (z - (r : ℂ) * Complex.exp ((θ : ℂ) * I)) I)) =
    (2 : ℝ) • a z := by
  let f (p : ℝ × ℝ) := fderiv ℝ a (z - p.1 • phase p.2) (phase p.2)
  have hp := phase_cont.comp (continuous_snd (X := ℝ))
  have hc : Continuous f := ((ha.continuous_fderiv (by simp)).comp
    (continuous_const.sub (continuous_fst.smul hp))).clm_apply hp
  have he : (∫ r in (0 : ℝ)..4, ∫ θ in (0 : ℝ)..τ, Complex.exp (-(θ : ℂ) * I) •
      (fderiv ℝ a (z - (r : ℂ) * phase θ) 1 +
        I • fderiv ℝ a (z - (r : ℂ) * phase θ) I)) =
      ∫ r in (0 : ℝ)..4, ∫ θ in (0 : ℝ)..τ, f (r, θ) := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 4)]
    exact Filter.Eventually.of_forall fun r hr => circle_radial a ha z r hr.1
  rw [swap_polar f hc] at he
  have hr (θ : ℝ) : (∫ r in (0 : ℝ)..4, f (r,θ)) = a z := radial_integral a ha hs hz θ
  simp only [hr, intervalIntegral.integral_const, sub_zero] at he
  refine (congrArg (fun b : B => Real.pi⁻¹ • b) he).trans ?_
  rw [smul_smul, mul_comm 2, inv_mul_cancel_left₀ Real.pi_ne_zero]

end NonlinearBKNMorphism.Dolbeault
