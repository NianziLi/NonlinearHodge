import NonlinearBKNMorphism.Geometry.Graphs.UnitaryFrame
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorIntrinsic
import Batteries.Tactic.OpenPrivate

/-!
# The metric density of the real symplectic top power

A real complex structure and a compatible positive symmetric form
determine a Hermitian vector space. The real and imaginary coordinates
of a unitary model give both the Gram determinant and the exterior
power. The formula applies to arbitrary ordered families of vectors.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Bochner
open private interleave_sum from NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The real dimension is even whenever the square of the endomorphism
is minus the identity. -/
theorem real_even_dim [FiniteDimensional ℝ V] (J : V →ₗ[ℝ] V) (sq : ∀ v, J (J v) = -v) :
    2 * (Module.finrank ℝ V / 2) = Module.finrank ℝ V := by
  let b := Module.finBasis ℝ V
  have he : J.comp J = -LinearMap.id := LinearMap.ext sq
  have hm := congrArg (LinearMap.toMatrix b b) he
  rw [LinearMap.toMatrix_comp b b b, map_neg, LinearMap.toMatrix_id] at hm
  have h := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_fin] at h
  rcases Nat.even_or_odd (Module.finrank ℝ V) with h₀ | h₁
  · obtain ⟨k,hk⟩ := h₀
    omega
  · rw [h₁.neg_one_pow] at h
    exact False.elim ((not_lt.mpr (mul_self_nonneg _)) (h.trans_lt neg_one_lt_zero))

private def realHermitian (J : V →ₗ[ℝ] V) (g : LinearMap.BilinForm ℝ V)
    (W : TwoForm V) (sq : ∀ v, J (J v) = -v)
    (pos : ∀ v, v ≠ 0 → 0 < g v v)
    (symm : ∀ v w, g v w = g w v)
    (comp : ∀ v w, g (J v) w = W ![v,w]) : Graphs.Hermitian V J where
  form := LinearMap.mk₂ ℝ (fun a b => (g a b : ℂ) + (g (J a) b : ℂ) * Complex.I)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)
  linear_I a b := by
    have hs (v w : V) : g v (J w) = -g (J v) w := by
      rw [symm,comp,comp,swap_two]
    have hh : g (J a) (J b) = g a b := by
      rw [hs, sq, map_neg, LinearMap.neg_apply, neg_neg]
    simp only [LinearMap.mk₂_apply, hh, hs a b, Complex.ofReal_neg]
    rw [mul_add, mul_left_comm Complex.I _ Complex.I, Complex.I_mul_I]
    ring
  symm a b := by
    simp only [LinearMap.mk₂_apply, symm a b, comp, swap_two W a b,
      star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg]
    ring
  pos a ha := by simpa using (pos a ha)

private theorem power_of_coordinates [FiniteDimensional ℝ V] {n : ℕ}
    (g : LinearMap.BilinForm ℝ V) (W : TwoForm V)
    (x y : Fin n → Module.Dual ℝ V)
    (hg : ∀ a b, g a b = ∑ i, (x i a * x i b + y i a * y i b))
    (hw : ∀ a b, W ![a,b] = ∑ i, (x i a * y i b - x i b * y i a))
    (v : Fin (2*n) → V) :
    |exteriorPower n W v| = (n.factorial : ℝ) *
      Real.sqrt |(Matrix.of fun i j => g (v i) (v j)).det| := by
  let I := ContinuousLinearMap.id ℝ V
  let M := Matrix.of fun i j => interleave x y i (v j)
  have gram : Matrix.of (fun i j => g (v i) (v j)) = M.transpose * M := by
    ext i j
    change g (v i) (v j) = ∑ l, interleave x y l (v i) * interleave x y l (v j)
    rw [interleave_sum x y (fun f : Module.Dual ℝ V => f (v i) * f (v j)),hg]
  have he (a b : V) : wedgeEval ![I a,I b] (Transgression.volumeForm x y) = W ![a,b] := by
    simp only [Transgression.volumeForm, Transgression.pair, map_sum, wedgeEval_pair,
      hw,I,ContinuousLinearMap.id_apply]
  have hh := exteriorPower_eq W I _ he ⟨n,x,y,rfl⟩ n
  rw [hh, ContinuousAlternatingMap.compContinuousLinearMap_apply, exteriorForm_apply,
    volumeForm_power, map_smul, wedgeEval_multi, smul_eq_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ n.factorial), gram, Matrix.det_mul,
    Matrix.det_transpose, ← sq, abs_of_nonneg (sq_nonneg M.det), Real.sqrt_sq_eq_abs]
  rfl

/-- The symplectic power and the real metric volume have the same density,
with the factorial of the complex dimension as normalization. -/
theorem real_power_density [FiniteDimensional ℝ V]
    (J : V →ₗ[ℝ] V) (g : LinearMap.BilinForm ℝ V) (W : TwoForm V)
    (sq : ∀ v, J (J v) = -v) (pos : ∀ v, v ≠ 0 → 0 < g v v)
    (symm : ∀ v w, g v w = g w v) (comp : ∀ v w, g (J v) w = W ![v,w])
    (v : Fin (2 * (Module.finrank ℝ V / 2)) → V) :
    |exteriorPower (Module.finrank ℝ V / 2) W v| =
      ((Module.finrank ℝ V / 2).factorial : ℝ) *
        Real.sqrt |(Matrix.of fun i j => g (v i) (v j)).det| := by
  let H := realHermitian J g W sq pos symm comp
  obtain ⟨m⟩ := H.model_nonempty sq
  let z (i : Fin (Module.finrank ℝ V / 2)) : V →ₗ[ℝ] ℂ :=
    { toFun := fun a => m.toEuclidean a i
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let x (i) := Complex.reLm.comp (z i)
  let y (i) := Complex.imLm.comp (z i)
  have he (a b : V) : (g a b : ℂ) + (W ![a,b] : ℂ) * Complex.I =
      ∑ i, z i b * star (z i a) := by
    rw [← comp]
    exact (m.isometric a b).symm
  refine power_of_coordinates g W x y ?_ ?_ v
  · intro a b
    have e := congrArg Complex.re (he a b)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero,
      Complex.re_sum, Complex.star_def, Complex.conj_re, Complex.conj_im,
      mul_neg, sub_neg_eq_add] at e
    exact e.trans (Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _))
  · intro a b
    have e := congrArg Complex.im (he a b)
    simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, add_zero, zero_add,
      Complex.im_sum, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg] at e
    refine e.trans (Finset.sum_congr rfl fun i _ => ?_)
    change -((z i b).re * (z i a).im) + (z i b).im * (z i a).re =
      (z i a).re * (z i b).im - (z i b).re * (z i a).im
    ring

end NonlinearBKNMorphism.Coupling.Global
