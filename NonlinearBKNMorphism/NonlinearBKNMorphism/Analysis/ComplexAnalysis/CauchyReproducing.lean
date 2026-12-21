import NonlinearBKNMorphism.Analysis.ComplexAnalysis.CauchyPolarDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Reproducing identity of the planar Cauchy kernel -/

noncomputable section

open Set MeasureTheory Complex
open scoped Convolution

namespace NonlinearHodge.PaperGeometry.CauchyTransform

def radialRate (g : ℂ → ℂ) (z : ℂ) (q : ℝ × ℝ) : ℂ :=
  -(fderiv ℝ g (z - (q.1 : ℂ) * direction q.2) (direction q.2))

def angularRate (g : ℂ → ℂ) (z : ℂ) (q : ℝ × ℝ) : ℂ :=
  -I * fderiv ℝ g (z - (q.1 : ℂ) * direction q.2) (I * direction q.2)

private theorem continuous_direction : Continuous direction := by
  unfold direction
  fun_prop

theorem continuous_radialRate {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (z : ℂ) :
    Continuous (radialRate g z) := by
  have hc : Continuous (fun q : ℝ × ℝ => z - (q.1 : ℂ) * direction q.2) :=
    continuous_const.sub ((continuous_ofReal.comp continuous_fst).mul
      (continuous_direction.comp continuous_snd))
  exact ((hg.continuous_fderiv one_ne_zero).comp hc |>.clm_apply
    (continuous_direction.comp continuous_snd)).neg

theorem continuous_angularRate {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (z : ℂ) :
    Continuous (angularRate g z) := by
  have hc : Continuous (fun q : ℝ × ℝ => z - (q.1 : ℂ) * direction q.2) :=
    continuous_const.sub ((continuous_ofReal.comp continuous_fst).mul
      (continuous_direction.comp continuous_snd))
  exact continuous_const.mul (((hg.continuous_fderiv one_ne_zero).comp hc).clm_apply
    (continuous_const.mul (continuous_direction.comp continuous_snd)))

private theorem ray_endpoints (g : ℂ → ℂ) (z : ℂ) (r : ℝ) :
    rayPullback g z r Real.pi = rayPullback g z r (-Real.pi) := by
  unfold rayPullback direction
  have h := Complex.exp_mul_I_periodic (-Real.pi : ℂ)
  have he : (-Real.pi : ℂ) + 2 * (Real.pi : ℂ) = Real.pi := by ring
  rw [he] at h
  simpa using congrArg (fun t => g (z - (r : ℂ) * t)) h

private theorem integral_radialRate {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (z : ℂ)
    {R : ℝ} (hR : 0 < R) (vanish : ∀ θ, rayPullback g z R θ = 0) (θ : ℝ) :
    (∫ r in Ioo (0 : ℝ) R, radialRate g z (r, θ)) = -g z := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R)
    (f := fun r => rayPullback g z r θ) (f' := fun r => radialRate g z (r,θ))
    (fun r _ => radial_derivative g z r θ ((hg.differentiable one_ne_zero).differentiableAt))
    (((continuous_radialRate hg z).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  rw [h, vanish]
  simp [rayPullback]

private theorem integral_angularRate {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (z : ℂ)
    (r : ℝ) (hr : 0 < r) :
    (∫ θ in Ioo (-Real.pi) Real.pi, angularRate g z (r, θ)) = 0 := by
  have hθ : Continuous (fun θ => (-(r • (fderiv ℝ g
      (z - (r : ℂ) * direction θ)) (I * direction θ)))) := by
    have hc : Continuous (fun θ => z - (r : ℂ) * direction θ) :=
      continuous_const.sub (continuous_const.mul continuous_direction)
    exact ((((hg.continuous_fderiv one_ne_zero).comp hc).clm_apply
      (continuous_const.mul continuous_direction)).const_smul r).neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -Real.pi) (b := Real.pi)
    (f := fun θ => rayPullback g z r θ)
    (fun θ _ => angular_derivative g z r θ ((hg.differentiable one_ne_zero).differentiableAt))
    (hθ.intervalIntegrable _ _)
  rw [ray_endpoints, sub_self] at h
  have he : ((r : ℂ)) ≠ 0 := by exact_mod_cast hr.ne'
  have eq (θ : ℝ) : angularRate g z (r, θ) = (I / (r : ℂ)) *
      (-(r • (fderiv ℝ g (z - (r : ℂ) * direction θ)) (I * direction θ))) := by
    unfold angularRate
    rw [Complex.real_smul, div_eq_mul_inv, mul_neg]
    symm
    calc
      _ = ((r : ℂ)⁻¹ * (r : ℂ)) * (-I * fderiv ℝ g (z - (r : ℂ) * direction θ) (I * direction θ)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ he, one_mul]
  simp_rw [eq]
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), h, mul_zero]

private theorem weighted_eq_rates {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (z : ℂ)
    (q : ℝ × ℝ) (hq : 0 < q.1) :
    q.1 • (cauchyKernel (Complex.polarCoord.symm q) *
      LocalDolbeault.dbar g (z - Complex.polarCoord.symm q) 1) =
      -((2 : ℂ) * (Real.pi : ℂ))⁻¹ * (radialRate g z q + angularRate g z q) := by
  rcases q with ⟨r, θ⟩
  have smooth := (hg.differentiable one_ne_zero).differentiableAt
    (x := z - (r : ℂ) * direction θ)
  rw [polar_eq_direction, Complex.real_smul, weighted_kernel_dbar g z r θ hq smooth,
    (radial_derivative g z r θ smooth).deriv, (angular_derivative g z r θ smooth).deriv]
  unfold radialRate angularRate
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have e (d : ℂ) : I * (r : ℂ)⁻¹ * -(r • d) = -I * d := by
    rw [Complex.real_smul]
    calc
      _ = ((r : ℂ)⁻¹ * (r : ℂ)) * (-I * d) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hr, one_mul]
  rw [e]

open scoped BigOperators in
/-- The distributional reproducing identity, expressed using ordinary
Bochner integrals of compactly supported C¹ test functions. -/
theorem reproduce (g : ℂ → ℂ) (hg : ContDiff ℝ 1 g) (compact : HasCompactSupport g) (z : ℂ) :
    transform cauchyKernel (fun x => LocalDolbeault.dbar g x 1) z = g z := by
  obtain ⟨r, hr⟩ := compact.isBounded.subset_ball z
  let R := max r 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  have outside {t : ℂ} (ht : R ≤ ‖t‖) : z - t ∉ tsupport g := by
    intro h
    have hdist := Metric.mem_ball.mp (hr h)
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg] at hdist
    exact (not_lt_of_ge ((le_max_left r 1).trans ht)) hdist
  have vanish (θ : ℝ) : rayPullback g z R θ = 0 := by
    have hnorm : ‖(R : ℂ) * direction θ‖ = R := by
      rw [norm_mul, direction, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hR]
    change g (z - (R : ℂ) * direction θ) = 0
    exact image_eq_zero_of_notMem_tsupport (outside hnorm.ge)
  let A := Ioo (0 : ℝ) R
  let B := Ioo (-Real.pi) Real.pi
  let F (q : ℝ × ℝ) := q.1 • (cauchyKernel (Complex.polarCoord.symm q) *
    LocalDolbeault.dbar g (z - Complex.polarCoord.symm q) 1)
  have hsub : A ×ˢ B ⊆ Complex.polarCoord.target :=
    Set.prod_mono (fun _ h => h.1) Subset.rfl
  have hOutside (q : ℝ × ℝ) (hq : q ∈ Complex.polarCoord.target \ (A ×ˢ B)) : F q = 0 := by
    have hqpos : 0 < q.1 := hq.1.1
    have hqR : R ≤ q.1 := le_of_not_gt (fun h => hq.2 ⟨⟨hqpos,h⟩,hq.1.2⟩)
    have hz : z - Complex.polarCoord.symm q ∉ tsupport g := by
      apply outside
      rwa [Complex.norm_polarCoord_symm, abs_of_pos hqpos]
    unfold F LocalDolbeault.dbar
    rw [fderiv_of_notMem_tsupport ℝ hz]
    simp [LocalDolbeault.antiPart]
  have hAInt : IntegrableOn (radialRate g z) (A ×ˢ B) :=
    ((continuous_radialRate hg z).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hBInt : IntegrableOn (angularRate g z) (A ×ˢ B) :=
    ((continuous_angularRate hg z).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hleft : ∫ q in A ×ˢ B, radialRate g z q = -(2 * (Real.pi : ℂ)) * g z := by
    have hfun (θ : ℝ) : (∫ r in A, radialRate g z (r, θ)) = -g z :=
      integral_radialRate hg z hR vanish θ
    change ∫ q in A ×ˢ B, radialRate g z q ∂(volume.prod volume) = _
    rw [← Measure.prod_restrict, integral_prod_symm _ (by rwa [Measure.prod_restrict])]
    simp_rw [hfun]
    rw [setIntegral_const]
    change (volume (Ioo (-Real.pi) Real.pi)).toReal • -g z = _
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),
      Complex.real_smul]
    push_cast
    ring
  have hright : ∫ q in A ×ˢ B, angularRate g z q = 0 := by
    change ∫ q in A ×ˢ B, angularRate g z q ∂(volume.prod volume) = 0
    rw [← Measure.prod_restrict, integral_prod _ (by rwa [Measure.prod_restrict])]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    exact integral_angularRate hg z r hr.1
  calc
    transform cauchyKernel (fun x => LocalDolbeault.dbar g x 1) z =
        ∫ q in Complex.polarCoord.target, F q :=
      (Complex.integral_comp_polarCoord_symm
        (fun t => cauchyKernel t * LocalDolbeault.dbar g (z - t) 1)).symm
    _ = ∫ q in A ×ˢ B, F q := by
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_Ioi.prod measurableSet_Ioo) hsub hOutside
    _ = ∫ q in A ×ˢ B, -((2 : ℂ) * (Real.pi : ℂ))⁻¹ *
        (radialRate g z q + angularRate g z q) := by
      apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      intro q hq
      exact weighted_eq_rates hg z q hq.1.1
    _ = g z := by
      rw [integral_const_mul, integral_add hAInt hBInt, hleft, hright, add_zero, ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero) : ((2 : ℂ) * (Real.pi : ℂ)) ≠ 0), one_mul]

/-- A scalar Dolbeault primitive of compactly supported data in one complex
variable. -/
theorem dbar_cauchy_eq (g : ℂ → ℂ) (hg : ContDiff ℝ 1 g) (compact : HasCompactSupport g)
    (z : ℂ) : LocalDolbeault.dbar (transform cauchyKernel g) z 1 = g z :=
  (dbar_transform cauchyKernel g locallyIntegrable_cauchyKernel hg compact z 1).trans
    (reproduce g hg compact z)

end NonlinearHodge.PaperGeometry.CauchyTransform
