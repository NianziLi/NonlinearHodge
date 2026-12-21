import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-! # The twisting map for a hyperkähler tangent space -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.HitchinTwist

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (A B : V →ₗ[ℝ] V)

def twist : V →ₗ[ℝ] V := (Real.sqrt 2)⁻¹ • (LinearMap.id + A.comp B)

def inverse : V →ₗ[ℝ] V := (Real.sqrt 2)⁻¹ • (LinearMap.id - A.comp B)

theorem two_sqrt_mul_inverse (v : V) :
    (2 * Real.sqrt 2) • inverse A B v = (2 : ℝ) • (v - A (B v)) := by
  change (2 * Real.sqrt 2) • ((Real.sqrt 2)⁻¹ • (v - A (B v))) = _
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ (by positivity : Real.sqrt (2 : ℝ) ≠ 0), mul_one]

variable (hA : ∀ v, A (A v) = -v) (hB : ∀ v, B (B v) = -v)
  (anti : ∀ v, B (A v) = -(A (B v)))

include hA hB anti in
theorem product_square (v : V) : A (B (A (B v))) = -v := by
  rw [anti, map_neg, hA, hB, neg_neg]

include hB hA anti in
theorem twist_intertwines (v : V) : twist A B (A v) = B (twist A B v) := by
  change (Real.sqrt 2)⁻¹ • (A v + A (B (A v))) =
    B ((Real.sqrt 2)⁻¹ • (v + A (B v)))
  rw [map_smul, map_add, anti v, map_neg, hA, neg_neg, anti (B v), hB, map_neg,
    neg_neg, add_comm]

private theorem inverse_sqrt_two_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

include hA hB anti in
theorem twist_inverse (v : V) : twist A B (inverse A B v) = v := by
  change (Real.sqrt 2)⁻¹ • ((Real.sqrt 2)⁻¹ • (v - A (B v)) +
    A (B ((Real.sqrt 2)⁻¹ • (v - A (B v))))) = _
  rw [map_smul, map_smul, ← smul_add, smul_smul, inverse_sqrt_two_sq, map_sub, map_sub,
    product_square A B hA hB anti]
  rw [show v - A (B v) + (A (B v) - -v) = v + v by abel,
    ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

include hA hB anti in
theorem inverse_twist (v : V) : inverse A B (twist A B v) = v := by
  change (Real.sqrt 2)⁻¹ • ((Real.sqrt 2)⁻¹ • (v + A (B v)) -
    A (B ((Real.sqrt 2)⁻¹ • (v + A (B v))))) = _
  rw [map_smul, map_smul, ← smul_sub, smul_smul, inverse_sqrt_two_sq, map_add, map_add,
    product_square A B hA hB anti]
  rw [show v + A (B v) - (A (B v) + -v) = v + v by abel,
    ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- The exact twisting map used in the variation of nonabelian Hodge
structure, as an invertible real linear map. -/
def twistEquiv : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofLinear (twist A B) (inverse A B)
    (LinearMap.ext (twist_inverse A B hA hB anti))
    (LinearMap.ext (inverse_twist A B hA hB anti))

end Linear

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (A B : V →ₗ[ℝ] V)
  (hA : ∀ v, A (A v) = -v) (hB : ∀ v, B (B v) = -v)
  (anti : ∀ v, B (A v) = -(A (B v)))
variable (orthA : ∀ u v, @inner ℝ V _ (A u) (A v) = @inner ℝ V _ u v)
  (orthB : ∀ u v, @inner ℝ V _ (B u) (B v) = @inner ℝ V _ u v)

include hA hB anti orthA orthB in
theorem twist_preserves_inner (u v : V) :
    @inner ℝ V _ (twist A B u) (twist A B v) = @inner ℝ V _ u v := by
  let J := A.comp B
  have hJ (x : V) : J (J x) = -x := product_square A B hA hB anti x
  have oJ (x y : V) : @inner ℝ V _ (J x) (J y) = @inner ℝ V _ x y :=
    (orthA (B x) (B y)).trans (orthB x y)
  have skew (x y : V) : @inner ℝ V _ (J x) y = -(@inner ℝ V _ x (J y)) := by
    have h := oJ x (J y)
    rw [hJ, inner_neg_right] at h
    exact (neg_eq_iff_eq_neg.mp h)
  change @inner ℝ V _ ((Real.sqrt 2)⁻¹ • (u + J u)) ((Real.sqrt 2)⁻¹ • (v + J v)) = _
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inverse_sqrt_two_sq,
    inner_add_left, inner_add_right, inner_add_right, oJ, skew]
  ring

section Difference

private theorem skew_of_orthogonal (J : V →ₗ[ℝ] V)
    (square : ∀ x, J (J x) = -x)
    (orth : ∀ x y, @inner ℝ V _ (J x) (J y) = @inner ℝ V _ x y) (x y : V) :
    @inner ℝ V _ (J x) y = -(@inner ℝ V _ x (J y)) := by
  have h := orth x (J y)
  rw [square, inner_neg_right] at h
  exact neg_eq_iff_eq_neg.mp h

include hA hB anti orthA orthB in
/-- Orthogonality and anticommutation make the difference a homothety of
ratio sqrt(2) on every vector. -/
theorem norm_difference_apply (v : V) : ‖A v - B v‖ = Real.sqrt 2 * ‖v‖ := by
  let J := A.comp B
  have hJ (x : V) : J (J x) = -x := product_square A B hA hB anti x
  have oJ (x y : V) : @inner ℝ V _ (J x) (J y) = @inner ℝ V _ x y :=
    (orthA (B x) (B y)).trans (orthB x y)
  have hz : @inner ℝ V _ v (J v) = 0 := by
    have hs := skew_of_orthogonal J hJ oJ v v
    rw [← real_inner_comm (J v) v] at hs
    linarith
  have hcross : @inner ℝ V _ (A v) (B v) = 0 :=
    (skew_of_orthogonal A hA orthA v (B v)).trans (by rw [show A (B v) = J v from rfl, hz, neg_zero])
  have hcross' : @inner ℝ V _ (B v) (A v) = 0 := (real_inner_comm _ _).trans hcross
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    orthA, orthB, hcross, hcross', real_inner_self_eq_norm_sq]
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

include hA hB anti orthA orthB in
/-- The exact operator norm in the twisted Simpson formulas, for a
positive-dimensional tangent space. -/
theorem norm_difference [Nontrivial V] (a b : V →L[ℝ] V)
    (ha : a.toLinearMap = A) (hb : b.toLinearMap = B) :
    ‖a - b‖ = Real.sqrt 2 := by
  have hx (x : V) : ‖(a - b) x‖ = Real.sqrt 2 * ‖x‖ := by
    change ‖a.toLinearMap x - b.toLinearMap x‖ = _
    rw [ha, hb]
    exact norm_difference_apply A B hA hB anti orthA orthB x
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun x => (hx x).le)
  · obtain ⟨x, h⟩ := exists_ne (0 : V)
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
    rw [← hx]
    exact (a - b).le_opNorm x

end Difference

end NonlinearHodge.PaperGeometry.HitchinTwist
