module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Royden's curvature inequality

Algebraic input to Theorem 3.21. We use the negative of the lowered curvature
tensor, linear in slots one and three. We subtract the constant-curvature
model, then sum over the four phases by induction. The estimate of the
Gram term uses an orthonormal basis of the span, so no choice of a frame
diagonalizing the differential is required.
-/

public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open Finset

namespace NonlinearBKNMorphism.Schwarz

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The algebraic symmetries used here of −⟨F(x,ȳ)z,w⟩. -/
structure KahlerTensor (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  R : V → V → V → V → ℂ
  add₁ : ∀ u v b c d, R (u+v) b c d = R u b c d + R v b c d
  add₂ : ∀ u v a c d, R a (u+v) c d = R a u c d + R a v c d
  mul₁ : ∀ (s : ℂ) x y z w, R (s • x) y z w = s * R x y z w
  mul₂ : ∀ (s : ℂ) x y z w, R x (s • y) z w = conj s * R x y z w
  symm₁ : ∀ a b c d, R a b c d = R c b a d
  symm₂ : ∀ a b c d, R a b c d = R a d c b

namespace KahlerTensor

variable (T : KahlerTensor V)

def K (u v : V) : ℝ := (T.R u u v v).re

theorem symm (u v : V) : T.K u v = T.K v u := by
  unfold K
  rw [T.symm₁ u, T.symm₂ v]

theorem zero_left (v : V) : T.K 0 v = 0 := by
  have h := T.mul₁ 0 (0 : V) 0 v v
  simp only [zero_smul, zero_mul] at h
  simp [K, h]

/-- Subtract the constant holomorphic sectional curvature model. -/
def shifted (κ : ℝ) : KahlerTensor V where
  R a b c d := T.R a b c d - κ / (2 : ℂ) *
    (⟪b,a⟫_ℂ * ⟪d,c⟫_ℂ + ⟪d,a⟫_ℂ * ⟪b,c⟫_ℂ)
  add₁ := by intros; rw [T.add₁, inner_add_right, inner_add_right]; ring
  add₂ := by intros; rw [T.add₂, inner_add_left, inner_add_left]; ring
  mul₁ := by intros; rw [T.mul₁, inner_smul_right, inner_smul_right]; ring
  mul₂ := by intros; rw [T.mul₂, inner_smul_left, inner_smul_left]; ring
  symm₁ := by intro a b c d; rw [T.symm₁ a]; ring
  symm₂ := by intro a b c d; rw [T.symm₂ a]; ring

theorem shifted_K (κ : ℝ) (u v : V) :
    (T.shifted κ).K u v = T.K u v - κ / 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 + ‖⟪u,v⟫_ℂ‖ ^ 2) := by
  have h : ⟪v,u⟫_ℂ * ⟪u,v⟫_ℂ = (↑(‖⟪u,v⟫_ℂ‖ ^ 2) : ℂ) := by
    rw [← inner_conj_symm, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [K, shifted, h, inner_self_eq_norm_sq_to_K]
  simp [sq]

theorem shifted_diag (κ : ℝ) (u : V) :
    (T.shifted κ).K u u = T.K u u - κ * ‖u‖ ^ 4 := by
  rw [shifted_K, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)]
  ring

private theorem add₃ (u v a b d : V) :
    T.R a b (u+v) d = T.R a b u d + T.R a b v d := by
  rw [T.symm₁ a b (u+v), T.add₁, T.symm₁ u, T.symm₁ v]

private theorem add₄ (u v a b c : V) :
    T.R a b c (u+v) = T.R a b c u + T.R a b c v := by
  rw [T.symm₂ a b c (u+v), T.add₂, T.symm₂ a u, T.symm₂ a v]

private theorem mul₃ (s : ℂ) (a b c d : V) :
    T.R a b (s • c) d = s * T.R a b c d := by
  rw [T.symm₁, T.mul₁, T.symm₁ c]

private theorem mul₄ (s : ℂ) (a b c d : V) :
    T.R a b c (s • d) = conj s * T.R a b c d := by
  rw [T.symm₂, T.mul₂, T.symm₂ a d]

private theorem pair_sum (u v : V) :
    T.R (u+v) (u+v) (u+v) (u+v) + T.R (u-v) (u-v) (u-v) (u-v) =
      2 * (T.R u u u u + T.R v v v v + 4 * T.R u u v v +
        T.R u v u v + T.R v u v u) := by
  rw [show u-v = u + (-1 : ℂ) • v by simp [sub_eq_add_neg]]
  simp only [T.add₁, T.add₂, T.add₃, T.add₄, T.mul₁, T.mul₂,
    T.mul₃, T.mul₄, map_neg, map_one, T.symm₁ v v u u, T.symm₂ u v v u,
    T.symm₁ v u u v]
  ring

private theorem four_phase (u v : V) :
    T.K (u+v) (u+v) + T.K (u-v) (u-v) +
    (T.K (u+Complex.I • v) (u+Complex.I • v) + T.K (u-Complex.I • v) (u-Complex.I • v)) =
      4 * (T.K u u + T.K v v + 4 * T.K u v) := by
  unfold K
  rw [← Complex.add_re, ← Complex.add_re, T.pair_sum, T.pair_sum u (Complex.I • v)]
  simp only [T.mul₁, T.mul₂, T.mul₃, T.mul₄, Complex.conj_I, Complex.add_re, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

private theorem cross (u v w : V) :
    T.K (u+v) w + T.K (u-v) w + (T.K (u+Complex.I • v) w + T.K (u-Complex.I • v) w) =
      4 * (T.K u w + T.K v w) := by
  unfold K
  rw [show u-v = u + (-1 : ℂ) • v by simp [sub_eq_add_neg],
    show u-Complex.I • v = u + (-Complex.I) • v by simp [sub_eq_add_neg]]
  simp only [T.add₁, T.add₂, T.mul₁, T.mul₂, map_neg, map_one, Complex.conj_I,
    Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  ring

private def D (v : ι → V) (s : Finset ι) : ℝ :=
  2 * (∑ i ∈ s, ∑ j ∈ s, T.K (v i) (v j)) - ∑ i ∈ s, T.K (v i) (v i)

private theorem D_insert [DecidableEq ι] (v : ι → V) (s : Finset ι) (a : ι) (ha : a ∉ s) :
    T.D v (insert a s) =
      T.D v s + T.K (v a) (v a) + 4 * ∑ i ∈ s, T.K (v a) (v i) := by
  have h : (∑ i ∈ s, T.K (v i) (v a)) = ∑ i ∈ s, T.K (v a) (v i) :=
    sum_congr rfl fun _ _ => T.symm _ _
  simp only [D, sum_insert ha, sum_add_distrib, h]
  ring

private theorem phases (h : ∀ u, 0 ≤ T.K u u) (v : ι → V) (s : Finset ι) (x : V) :
    0 ≤ T.D v s + T.K x x + 4 * ∑ i ∈ s, T.K x (v i) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simpa [D] using h x
  | @insert a s ha ih =>
    rw [T.D_insert v s a ha, sum_insert ha, T.symm x (v a)]
    have hdiag := T.four_phase x (v a)
    have hmix := sum_congr (s₁ := s) rfl (fun i _ => T.cross x (v a) (v i))
    simp only [sum_add_distrib, ← mul_sum] at hmix
    rw [T.symm x (v a)] at hdiag
    linarith only [hdiag, hmix, ih (x+v a), ih (x-v a), ih (x+Complex.I • v a),
      ih (x-Complex.I • v a)]

/-- Four-phase sum estimate, independent of the dimension of the span. -/
theorem twice_sum_ge_diag (h : ∀ u, 0 ≤ T.K u u) (v : ι → V) (s : Finset ι) :
    (∑ i ∈ s, T.K (v i) (v i)) ≤ 2 * ∑ i ∈ s, ∑ j ∈ s, T.K (v i) (v j) := by
  simpa [D, T.zero_left, sub_nonneg] using T.phases h v s 0

variable [Fintype ι]

private def A (v : ι → V) (x : V) : V := ∑ i, ⟪v i,x⟫_ℂ • v i

private theorem cross_norm (x y : V) :
    ⟪x,y⟫_ℂ * ⟪y,x⟫_ℂ = (↑(‖⟪x,y⟫_ℂ‖ ^ 2) : ℂ) := by
  rw [← inner_conj_symm y x, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem gram_sum {α : Type*} [Fintype α]
    (b : OrthonormalBasis α ℂ V) (v : ι → V) :
    (∑ k, ‖A v (b k)‖ ^ 2) = ∑ i, ∑ j, ‖⟪v i, v j⟫_ℂ‖ ^ 2 := by
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_sum]
  have h (x : V) : (↑(‖x‖ ^ 2) : ℂ) = ⟪x,x⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  simp only [h, A, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    inner_conj_symm, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ k, ⟪v j,v i⟫_ℂ * (⟪v i,b k⟫_ℂ * ⟪b k,v j⟫_ℂ) := sum_congr rfl (fun k _ => by ring)
    _ = _ := by rw [← mul_sum, b.sum_inner_mul_inner, mul_comm, cross_norm]

private theorem gram_cs {α : Type*} [Fintype α]
    (b : OrthonormalBasis α ℂ V) (v : ι → V) :
    (∑ i, ‖v i‖ ^ 2) ^ 2 ≤ Fintype.card α * ∑ i, ∑ j, ‖⟪v i, v j⟫_ℂ‖ ^ 2 := by
  let f (k : α) : ℝ := ∑ i, ‖⟪b k, v i⟫_ℂ‖ ^ 2
  have hf (k : α) : f k ≤ ‖A v (b k)‖ := by
    have hg : ⟪b k,A v (b k)⟫_ℂ = ↑(f k) := by
      simp only [A, inner_sum, inner_smul_right, f, Complex.ofReal_sum]
      exact sum_congr rfl fun i _ => by rw [mul_comm, cross_norm]
    have hu := norm_inner_le_norm (𝕜 := ℂ) (b k) (A v (b k))
    rw [hg, b.orthonormal.norm_eq_one, one_mul, Complex.norm_real, Real.norm_eq_abs] at hu
    exact (le_abs_self _).trans hu
  have ht : ∑ k, f k = ∑ i, ‖v i‖ ^ 2 := by
    unfold f
    rw [sum_comm]
    simp_rw [b.sum_sq_norm_inner_right]
  rw [← ht, ← gram_sum b]
  have hs : (∑ k, f k) ^ 2 ≤ Fintype.card α * ∑ k, f k ^ 2 := by
    simpa using (sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) f)
  exact hs.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ =>
    pow_le_pow_left₀ (by unfold f; positivity) (hf k) 2) (by positivity))

/-- Hilbert–Schmidt lower bound for the Gram matrix of an arbitrary tuple. -/
theorem gram_rank (v : ι → V) :
    (∑ i, ‖v i‖ ^ 2) ^ 2 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range v)) *
      ∑ i, ∑ j, ‖⟪v i, v j⟫_ℂ‖ ^ 2 := by
  let W := Submodule.span ℂ (Set.range v)
  let w (i : ι) : W := ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  let _ : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have h := gram_cs (stdOrthonormalBasis ℂ W) w
  rw [Fintype.card_fin] at h
  exact h

/-- Royden's algebraic estimate, with an upper bound d for the rank. This
includes the vanishing tuple, with no division by the actual local rank. -/
theorem royden (v : ι → V) {κ : ℝ} (hκ : 0 ≤ κ)
    (hsec : ∀ u : V, κ * ‖u‖ ^ 4 ≤ T.K u u)
    {d : ℕ} (hd : 0 < d) (hr : Module.finrank ℂ (Submodule.span ℂ (Set.range v)) ≤ d) :
    κ * (d + 1) / d * (∑ i, ‖v i‖ ^ 2) ^ 2 ≤ 2 * ∑ i, ∑ j, T.K (v i) (v j) := by
  have h (u : V) : 0 ≤ (T.shifted κ).K u u := by rw [T.shifted_diag]; exact sub_nonneg.mpr (hsec u)
  have ht := (sum_nonneg fun i _ => h (v i)).trans
    ((T.shifted κ).twice_sum_ge_diag h v univ)
  simp only [shifted_K, sum_sub_distrib, ← mul_sum, sum_add_distrib, ← sum_mul] at ht
  have hg := (gram_rank v).trans (mul_le_mul_of_nonneg_right
    (show (Module.finrank ℂ (Submodule.span ℂ (Set.range v)) : ℝ) ≤ d by exact_mod_cast hr)
    (by positivity))
  have hd' : 0 < (d : ℝ) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hd']
  linarith only [mul_le_mul_of_nonneg_left ht hd'.le, mul_le_mul_of_nonneg_left hg hκ]

end KahlerTensor
end NonlinearBKNMorphism.Schwarz
