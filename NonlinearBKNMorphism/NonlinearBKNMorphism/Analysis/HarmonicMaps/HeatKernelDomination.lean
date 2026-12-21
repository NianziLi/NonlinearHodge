import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatGaussianKernel
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatGaussianMass
import Mathlib.Tactic.GCongr

noncomputable section
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- A lower distance bound permits diffusion at time C²t on the right.
The power Cⁿ compensates for the change in the Gaussian prefactor. -/
theorem kernel_dilate {C t : ℝ} (hC : 1 ≤ C) (ht : 0 < t) (r d : E)
    (hd : ‖d‖ ≤ C * ‖r‖) :
    kernel t r ≤ C ^ Module.finrank ℝ E * kernel (C^2*t) d := by
  have hpos : 0 < C := zero_lt_one.trans_le hC
  have ha : -‖r‖ ^ 2 / (4*t) ≤ -‖d‖ ^ 2 / (4*(C^2*t)) := by
    have hs := pow_le_pow_left₀ (norm_nonneg d) hd 2
    rw [mul_pow] at hs
    field_simp
    linarith only [hs]
  have hp : Real.sqrt (4 * Real.pi * (C^2*t)) = C * Real.sqrt (4 * Real.pi * t) := by
    rw [show 4 * Real.pi * (C^2*t) = C^2 * (4*Real.pi*t) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos.le]
  have he : C * (Real.sqrt (4 * Real.pi * (C^2*t)))⁻¹ =
      (Real.sqrt (4 * Real.pi * t))⁻¹ := by
    rw [hp, mul_inv_rev]
    field_simp
  unfold kernel
  rw [← mul_assoc, ← mul_pow, he]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ha) (by positivity)

private lemma two_terms {t D C K a b : ℝ} (ht : 0 < t) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (ha : |a| ≤ C^4 * D^3) (hb : |b| ≤ C^4 * D) :
    |(a / (4*t^2) - b / (2*t)) * K| ≤ C^4 * (D^3 / t^2 + D / t) * K := by
  rw [abs_mul, abs_of_nonneg hK]
  apply mul_le_mul_of_nonneg_right _ hK
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_div, abs_of_pos (show 0 < 4*t^2 by positivity),
    abs_of_pos (show 0 < 2*t by positivity)]
  have ha' : |a| / (4*t^2) ≤ C^4 * D^3 / t^2 :=
    div_le_div₀ (by positivity) ha (by positivity) (by linarith [sq_nonneg t])
  have hb' : |b| / (2*t) ≤ C^4 * D / t :=
    div_le_div₀ (by positivity) hb ht (by linarith)
  exact (add_le_add ha' hb').trans_eq (by ring)

omit [FiniteDimensional ℝ E] in
private lemma pair_estimate {C D : ℝ} (hC : 1 ≤ C) (hD : 0 ≤ D) {u w : E}
    (hu : ‖u‖ ≤ C * D) (hw : ‖w‖ ≤ C) :
    |inner ℝ u w| ≤ C ^ 4 * D := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  calc
    |inner ℝ u w| ≤ ‖u‖ * ‖w‖ := abs_real_inner_le_norm u w
    _ ≤ (C * D) * C := mul_le_mul hu hw (norm_nonneg _) (by positivity)
    _ = C^2 * D := by ring
    _ ≤ C^4 * D := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (by decide)) hD

/-- A coefficient difference in one slot of the Hessian removes one
power of the spatial singularity. -/
theorem kernel_mixed_bound {C t : ℝ} (hC : 1 ≤ C) (ht : 0 < t) (r d u w : E)
    (hr : ‖r‖ ≤ C * ‖d‖) (hu : ‖u‖ ≤ C * ‖d‖) (hw : ‖w‖ ≤ C) :
    |fderiv ℝ (fderiv ℝ (kernel t)) r u w| ≤
      C^4 * (‖d‖^3 / t^2 + ‖d‖ / t) * kernel t r := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  rw [kernel_hessian ht]
  refine two_terms ht (norm_nonneg _) (kernel_nonneg _ _) ?_
    (pair_estimate hC (norm_nonneg _) hu hw)
  rw [abs_mul]
  calc
    |inner ℝ r u| * |inner ℝ r w| ≤ (‖r‖ * ‖u‖) * (‖r‖ * ‖w‖) :=
      mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _) (abs_nonneg _)
        (by positivity)
    _ ≤ ((C * ‖d‖) * (C * ‖d‖)) * ((C * ‖d‖) * C) := by gcongr
    _ = C^4 * ‖d‖^3 := by ring

private lemma diagonal_diff {C t : ℝ} (hC : 1 ≤ C) (ht : 0 < t) (r d u w : E)
    (hr : ‖r‖ ≤ C * ‖d‖) (hu : ‖u‖ ≤ C) (hw : ‖w‖ ≤ C) (huw : ‖w-u‖ ≤ C * ‖d‖) :
    let H := fderiv ℝ (fderiv ℝ (kernel t)) r
    |H u u - H w w| ≤ 2 * (C^4 * (‖d‖^3 / t^2 + ‖d‖ / t) * kernel t r) := by
  let H := fderiv ℝ (fderiv ℝ (kernel t)) r
  have hsym : H u (w-u) = H (w-u) u := by
    unfold H
    rw [kernel_hessian ht, kernel_hessian ht, real_inner_comm (w-u) u,
      mul_comm (inner ℝ r u)]
  have he : H w w - H u u = H (w-u) w + H (w-u) u := by
    rw [← hsym, map_sub, sub_apply, map_sub]
    ring
  change |H u u - H w w| ≤ _
  rw [abs_sub_comm, he, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (kernel_mixed_bound hC ht r d _ w hr huw hw)
    (kernel_mixed_bound hC ht r d _ u hr huw hu))

private lemma drift_bound {C t : ℝ} (hC : 1 ≤ C) (ht : 0 < t) (r d z : E)
    (hr : ‖r‖ ≤ C * ‖d‖) (hz : ‖z‖ ≤ C) :
    |fderiv ℝ (kernel t) r z| ≤ C^4 * (‖d‖^3 / t^2 + ‖d‖ / t) * kernel t r := by
  rw [kernel_deriv ht]
  simpa only [zero_div, zero_sub] using
    (two_terms (a := 0) (C := C) ht (norm_nonneg d) (kernel_nonneg t r)
      (by rw [abs_zero]; positivity) (pair_estimate hC (norm_nonneg d) hr hz))

/-- A simultaneous bound for the perturbed trace and the drift, in
terms of a single Euclidean Gaussian in the integration variable. -/
theorem kernel_defect_bound {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) (C : ℝ) (hC : 1 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {t : ℝ}, 0 < t → ∀ (r d z : E) (v : ι → E),
      ‖r‖ ≤ C * ‖d‖ → ‖d‖ ≤ C * ‖r‖ → (∀ i, ‖v i‖ ≤ C) →
      (∀ i, ‖v i - e i‖ ≤ C * ‖d‖) → ‖z‖ ≤ C →
      let H := fderiv ℝ (fderiv ℝ (kernel t)) r
      |(∑ i, (H (e i) (e i) - H (v i) (v i))) - fderiv ℝ (kernel t) r z| ≤
        M * ((‖d‖ ^ 3 / t ^ 2 + ‖d‖ / t) * kernel (C^2 * t) d) := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  let a := (Fintype.card ι : ℝ) * 2 + 1
  have ha : 0 ≤ a := by unfold a; positivity
  refine ⟨a * C^4 * C^Module.finrank ℝ E, by positivity, ?_⟩
  intro t ht r d z v hr hd hv hv' hz
  let H := fderiv ℝ (fderiv ℝ (kernel t)) r
  let F := fun i => H (e i) (e i) - H (v i) (v i)
  let W := ‖d‖ ^ 3 / t ^ 2 + ‖d‖ / t
  let R := C^4 * W * kernel t r
  have hW : 0 ≤ W := by unfold W; positivity
  have hi (i : ι) : |F i| ≤ 2 * R :=
    diagonal_diff hC ht r d (e i) (v i) hr ((e.norm_eq_one i).le.trans hC) (hv i) (hv' i)
  have hsum : |∑ i, F i| ≤ (Fintype.card ι : ℝ) * (2 * R) := by
    refine (Finset.abs_sum_le_sum_abs F _).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i))
  change |(∑ i, F i) - fderiv ℝ (kernel t) r z| ≤ _
  calc
    _ ≤ (Fintype.card ι : ℝ) * (2 * R) + R :=
      (abs_sub _ _).trans (add_le_add hsum (drift_bound hC ht r d z hr hz))
    _ = a * (C^4 * W) * kernel t r := by unfold R a; ring
    _ ≤ a * (C^4 * W) * (C^Module.finrank ℝ E * kernel (C^2 * t) d) :=
      mul_le_mul_of_nonneg_left (kernel_dilate hC ht r d hd) (by positivity)
    _ = _ := by unfold W; ring

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
