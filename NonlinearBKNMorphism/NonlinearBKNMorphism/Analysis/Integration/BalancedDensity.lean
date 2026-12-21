import NonlinearBKNMorphism.Analysis.Integration.BalancedFrame
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Volume normalization of a positive bivector density

In real dimension m greater than two, division by a positive scalar ρ
should give the inverse bivector of a Hermitian form with volume density
ρ. The determinant equation is ρ^(m-2) = det D. We derive this equation,
solve it and prove uniqueness. The fundamental two-form is the imaginary
part of the recovered Hermitian form, and its normalized volume is given
by the square root of the determinant.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.PositiveBivector
open Matrix
open scoped Matrix

variable {m : ℕ}

/-- The real determinant of a nonsingular skew matrix is positive.
The line segment from the identity cannot meet the singular matrices. -/
theorem skew_det_pos (M : Matrix (Fin m) (Fin m) ℝ) (skew : M.transpose = -M)
    (hne : M.det ≠ 0) : 0 < M.det := by
  let R (t : ℝ) := (1 - t) • (1 : Matrix (Fin m) (Fin m) ℝ) + t • M
  have nozero (t : ℝ) (ht : t ≤ 1) : (R t).det ≠ 0 := by
    rcases ht.eq_or_lt with ht|ht
    · simpa [ht,R] using hne
    intro h
    obtain ⟨u,hu,he⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := R t)).mpr h
    have alt : u ⬝ᵥ M *ᵥ u = 0 := by
      have e : u ⬝ᵥ M *ᵥ u = -(u ⬝ᵥ M *ᵥ u) := by
        calc
          _ = (M.transpose *ᵥ u) ⬝ᵥ u := by rw [mulVec_transpose, dotProduct_mulVec]
          _ = _ := by rw [skew, neg_mulVec, neg_dotProduct, dotProduct_comm]
      linarith
    have e := congrArg (fun v => u ⬝ᵥ v) he
    simp only [R, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, alt, mul_zero, add_zero, dotProduct_zero] at e
    exact hu (dotProduct_self_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_pos.mpr ht).ne'))
  have hc : Continuous (fun t => (R t).det) :=
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).matrix_det
  by_contra! h
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (R 1).det (R 0).det from by simp [R,h])
  exact nozero t ht.2 he

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {b : Module.Basis (Fin m) ℝ B} {J : B →L[ℝ] B} (P : PositiveBivector b J)

def matrix : Matrix (Fin m) (Fin m) ℝ := Matrix.of P.D

def scale (r : ℝ) (hr : 0 < r) : PositiveBivector b J where
  D i j := r * P.D i j
  square := P.square
  skew q := by simp only [mul_assoc, ← Finset.mul_sum, P.skew q, mul_neg]
  invariant q := by simp only [mul_assoc, ← Finset.mul_sum, P.invariant q]
  positive c hc := by
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_pos hr (P.positive c hc)

theorem matrix_scale (r : ℝ) (hr : 0 < r) : (P.scale r hr).matrix = r • P.matrix := rfl

variable [FiniteDimensional ℝ B]

theorem matrix_skew : P.matrix.transpose = -P.matrix := by
  ext i j
  have hp := P.skew_eval (b.coord i) (b.coord j)
  rw [P.sharp_eval,P.sharp_eval] at hp
  change P.D j i = -P.D i j
  simpa [Module.Basis.coord_apply, Finsupp.single_apply] using hp

theorem metric_re (v w : B) : (P.metric.form v w).re = -P.equiv.symm v (J w) := rfl

theorem metric_im (v w : B) : (P.metric.form v w).im = -P.equiv.symm v w := rfl

def fundamental : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j l => (P.metric.form (b j) (b l)).im

theorem matrix_mul_fundamental : P.matrix * P.fundamental.transpose = 1 := by
  ext i j
  have h : P.equiv (b.coord i) = ∑ l, P.D i l • b l := by
    change P.sharp (b.coord i) = _
    simp [sharp, Module.Basis.coord_apply, Finsupp.single_apply]
  have hv : (P.metric.form (b j) (P.equiv (b.coord i))).im = if i = j then 1 else 0 := by
    rw [P.metric.symm]
    simp [P.metric_im, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
  rw [h] at hv
  simpa only [matrix, fundamental, Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply,
    Matrix.of_apply, map_sum, map_smul, Complex.im_sum, Complex.real_smul,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using hv

theorem det_product : P.matrix.det * P.fundamental.det = 1 := by
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
    congrArg Matrix.det P.matrix_mul_fundamental

theorem det_positive : 0 < P.matrix.det :=
  skew_det_pos _ P.matrix_skew (left_ne_zero_of_mul_eq_one P.det_product)

theorem fundamental_eq_inverse : P.fundamental = P.matrix⁻¹.transpose := by
  have h := congrArg (P.matrix⁻¹ * ·) P.matrix_mul_fundamental
  rw [← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr P.det_positive.ne'),
    one_mul, mul_one] at h
  exact (congrArg Matrix.transpose h)

def density : ℝ := P.matrix.det ^ ((↑(m - 2) : ℝ)⁻¹)

theorem density_positive : 0 < P.density := Real.rpow_pos_of_pos P.det_positive _

theorem density_power (hm : 2 < m) : P.density ^ (m - 2) = P.matrix.det :=
  Real.rpow_inv_natCast_pow P.det_positive.le (by omega)

def divided (r : ℝ) (hr : 0 < r) : PositiveBivector b J :=
  P.scale r⁻¹ (inv_pos.mpr hr)

theorem volume_equation (hm : 2 < m) (r : ℝ) (hr : 0 < r) :
    (P.divided r hr).fundamental.det = r ^ 2 ↔ r ^ (m - 2) = P.matrix.det := by
  have h := (P.divided r hr).det_product
  rw [divided, matrix_scale, Matrix.det_smul, Fintype.card_fin, inv_pow, mul_assoc, ← div_eq_inv_mul, div_eq_iff
    (pow_ne_zero m hr.ne')] at h
  have hp : r ^ m = r ^ (m - 2) * r ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hm.le]
  rw [one_mul, hp] at h
  constructor
  · intro he
    rw [divided] at he
    rw [he] at h
    exact mul_right_cancel₀ (pow_ne_zero 2 hr.ne') h.symm
  · intro he
    rw [he] at h
    exact mul_left_cancel₀ P.det_positive.ne' h

/-- The pointwise normalization is unique in complex dimension at
least two. The exponent is singular in complex dimension one. -/
theorem volume_unique (hm : 2 < m) (r : ℝ) (hr : 0 < r) :
    (P.divided r hr).fundamental.det = r ^ 2 ↔ r = P.density := by
  rw [P.volume_equation hm r hr]
  constructor
  · intro he
    rw [density, ← he, Real.pow_rpow_inv_natCast hr.le (by omega)]
  · rintro rfl
    exact P.density_power hm

def root : PositiveBivector b J := P.divided P.density P.density_positive

theorem root_volume (hm : 2 < m) : P.root.fundamental.det = P.density ^ 2 :=
  (P.volume_unique hm _ P.density_positive).mpr rfl

theorem root_inverse :
    P.matrix * P.root.fundamental.transpose = P.density • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have h := P.root.matrix_mul_fundamental
  rw [root, divided, matrix_scale, smul_mul] at h
  rw [← h, smul_smul, mul_inv_cancel₀ P.density_positive.ne', one_smul]
  rfl

/-- Any two-form matrix and positive density with this weighted inverse
and this volume coincide with the constructed pair. -/
theorem root_unique (hm : 2 < m) (W : Matrix (Fin m) (Fin m) ℝ) (r : ℝ)
    (hr : 0 < r) (hvol : W.det = r ^ 2)
    (hinv : P.matrix * W.transpose = r • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    r = P.density ∧ W = P.root.fundamental := by
  have hw : (P.divided r hr).matrix * W.transpose = 1 := by
    rw [divided, matrix_scale, smul_mul, hinv, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have e := congrArg ((P.divided r hr).matrix⁻¹ * ·) hw
  rw [← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (P.divided r hr).det_positive.ne'), one_mul, mul_one] at e
  have hW : W = (P.divided r hr).fundamental := by
    rw [fundamental_eq_inverse, ← e, Matrix.transpose_transpose]
  rw [hW] at hvol
  have hρ := (P.volume_unique hm r hr).mp hvol
  exact ⟨hρ, by subst r; exact hW⟩

/-- The original density tensor is recovered by multiplying the unitary
contraction by the volume density of the normalized form. -/
theorem root_contraction (q : B →L[ℝ] B →L[ℝ] ℝ) :
    (∑ j, ∑ l, P.D j l * q (b j) (b l)) =
      P.density * ∑ i, (q (P.root.unitary.frame i) (J (P.root.unitary.frame i)) -
        q (J (P.root.unitary.frame i)) (P.root.unitary.frame i)) := by
  rw [← P.root.unitary_inverse]
  simp only [root, divided, scale, mul_assoc, ← Finset.mul_sum]
  rw [mul_inv_cancel_left₀ P.density_positive.ne']

end NonlinearBKNMorphism.Bochner.PositiveBivector
