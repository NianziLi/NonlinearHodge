import NonlinearBKNMorphism.Analysis.Integration.BalancedDensity

/-!
# Covariance of the normalized positive form

On a coordinate overlap the pushforward is a bivector density. Its
matrix transforms by congruence divided by the absolute Jacobian.
The determinant equation produces the density transformation of the
root, and the inverse equation produces the covariant transformation
of the fundamental form. Neither overlap identity for the reconstructed
metric is imposed separately.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.PositiveBivector

open Matrix
open scoped Matrix

variable {m : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {b : Module.Basis (Fin m) ℝ B} {J K : B →L[ℝ] B}
    (P : PositiveBivector b J) (Q : PositiveBivector b K)

def change (b : Module.Basis (Fin m) ℝ B) (τ : B →L[ℝ] B) : Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toMatrix b b τ.toLinearMap

variable [FiniteDimensional ℝ B]

/-- Tests on all bilinear forms determine the transformation of the
matrix of coefficients, including the density factor d. -/
theorem matrix_change (τ : B →L[ℝ] B) (d : ℝ)
    (h : ∀ q : B →L[ℝ] B →L[ℝ] ℝ,
      d * (∑ j, ∑ l, Q.D j l * q (b j) (b l)) =
        ∑ j, ∑ l, P.D j l * q (τ (b j)) (τ (b l))) :
    d • Q.matrix = change b τ * P.matrix * (change b τ).transpose := by
  ext i r
  let c := (b.coord i).toContinuousLinearMap
  let e := (b.coord r).toContinuousLinearMap
  have h' := h (c.smulRight e)
  change d * (∑ j, ∑ l, Q.D j l * (c (b j) * e (b l))) =
      ∑ j, ∑ l, P.D j l * (c (τ (b j)) * e (τ (b l))) at h'
  have hl : (∑ j, ∑ l, Q.D j l * (c (b j) * e (b l))) = Q.D i r := by
    simp [c,e,Module.Basis.coord_apply,Finsupp.single_apply]
  rw [hl] at h'
  change d * Q.D i r = _
  rw [h', Finset.sum_comm, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [matrix, Matrix.of_apply, change, Matrix.transpose_apply, LinearMap.toMatrix_apply]
  change P.D j l * (c (τ (b j)) * e (τ (b l))) = c (τ (b j)) * P.D j l * e (τ (b l))
  ring

variable {A : Matrix (Fin m) (Fin m) ℝ} {d : ℝ}

theorem density_change (hm : 2 < m) (hd : 0 < d) (jac : A.det ^ 2 = d ^ 2)
    (ch : d • Q.matrix = A * P.matrix * A.transpose) :
    d * Q.density = P.density := by
  have h := congrArg Matrix.det ch
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    mul_right_comm, ← sq, jac] at h
  have he : (d * Q.density) ^ (m - 2) = P.matrix.det := by
    rw [mul_pow, Q.density_power hm]
    apply mul_left_cancel₀ (pow_ne_zero 2 hd.ne')
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hm.le, h]
  conv_rhs => rw [density, ← he, Real.pow_rpow_inv_natCast (mul_pos hd Q.density_positive).le (by omega)]

theorem fundamental_change (hm : 2 < m) (hd : 0 < d) (jac : A.det ^ 2 = d ^ 2)
    (ch : d • Q.matrix = A * P.matrix * A.transpose) :
    A.transpose * Q.root.fundamental * A = P.root.fundamental := by
  have ha : A.det ≠ 0 := fun h => (pow_ne_zero 2 hd.ne') (by rw [← jac,h]; norm_num)
  have cancel {M R S : Matrix (Fin m) (Fin m) ℝ} (hM : M.det ≠ 0)
      (h : M * R = M * S) : R = S := by
    have e := congrArg (M⁻¹ * ·) h
    rwa [← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM), one_mul,
      ← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM), one_mul] at e
  apply Matrix.transpose_injective
  apply cancel P.det_positive.ne'
  apply cancel ha
  rw [P.root_inverse, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    ← mul_assoc, ← mul_assoc, ← ch, smul_mul, ← mul_assoc, Q.root_inverse, smul_mul,
    one_mul, smul_smul, P.density_change Q hm hd jac ch, mul_smul_comm, mul_one]

/-- Matrix covariance gives covariance of the fundamental form on
arbitrary real tangent vectors. -/
theorem imaginary_change (τ : B →L[ℝ] B)
    (h : (change b τ).transpose * Q.fundamental * change b τ = P.fundamental)
    (u v : B) : (Q.metric.form (τ u) (τ v)).im = (P.metric.form u v).im := by
  have entry (i r : Fin m) :
      (Q.metric.form (τ (b i)) (τ (b r))).im = (P.metric.form (b i) (b r)).im := by
    have hh := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i r) h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, change, LinearMap.toMatrix_apply,
      fundamental, Matrix.of_apply, Finset.sum_mul] at hh
    conv_lhs =>
      rw [← b.sum_repr (τ (b i)), ← b.sum_repr (τ (b r))]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Complex.im_sum, Complex.real_smul,
      Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero, Finset.mul_sum]
    rw [← hh]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [ContinuousLinearMap.coe_coe]
    ring
  conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
  conv_rhs => rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Complex.im_sum, Complex.real_smul,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero, entry]

/-- The Hermitian forms of the two normalized roots agree on overlaps. -/
theorem metric_change (hm : 2 < m) (τ : B →L[ℝ] B) (hd : 0 < d)
    (jac : (change b τ).det ^ 2 = d ^ 2)
    (ch : d • Q.matrix = change b τ * P.matrix * (change b τ).transpose)
    (complex : ∀ u, τ (J u) = K (τ u)) (u v : B) :
    Q.root.metric.form (τ u) (τ v) = P.root.metric.form u v := by
  have hi := P.root.imaginary_change Q.root τ (P.fundamental_change Q hm hd jac ch)
  apply Complex.ext
  · have h := hi u (J v)
    rw [complex] at h
    change (Q.root.metric.form (τ u) (K.toLinearMap (τ v))).im =
      (P.root.metric.form u (J.toLinearMap v)).im at h
    rwa [Q.root.metric.linear_I, P.root.metric.linear_I, Complex.I_mul_im, Complex.I_mul_im] at h
  · exact hi u v

end NonlinearBKNMorphism.Bochner.PositiveBivector
