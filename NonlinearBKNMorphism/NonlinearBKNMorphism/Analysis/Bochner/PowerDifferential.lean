import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Exterior differentiation of complementary components

On a real chart of dimension n+2, write an n-form in the coefficients
that omit two coordinates. At a point where at least one coefficient
is nonzero, a continuous simultaneous choice of sign is locally constant.
Thus both choices of orientation give the same test for closedness.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {x : E}
    {α : E → E [⋀^Fin n]→L[ℝ] ℝ} (b : Fin (n+2) → E)

/-- The complementary component of an n-form with the two coordinate
one-forms in the order i,j. The zero diagonal and cofactor signs
fix these components uniquely. -/
structure ComplementAt (q : Fin (n+2) → Fin (n+2) → E → ℝ)
    (α : E → E [⋀^Fin n]→L[ℝ] ℝ) (x : E) : Prop where
  diag : ∀ j, q j j =ᶠ[𝓝 x] fun _ => 0
  entry : ∀ j k, q (j.succAbove k) j =ᶠ[𝓝 x] fun y =>
    -((-1 : ℝ) ^ j.val) * (-1 : ℝ) ^ k.val * α y ((b ∘ j.succAbove) ∘ k.succAbove)

namespace ComplementAt

variable {b} {q p : Fin (n+2) → Fin (n+2) → E → ℝ}
    (h : ComplementAt b q α x) (ha : DifferentiableAt ℝ α x)

include h ha in
theorem continuous (i j : Fin (n+2)) : ContinuousAt (q i j) x := by
  by_cases he : i = j
  · subst i
    exact continuousAt_const.congr_of_eventuallyEq (h.diag j)
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq he
  exact (continuousAt_const.mul (ha.continuousAlternatingMap_apply_const
    ((b ∘ j.succAbove) ∘ k.succAbove)).continuousAt).congr_of_eventuallyEq (h.entry j k)

include h ha in
/-- The divergence of a column is exactly the exterior derivative,
up to the sign from omitting a vector. -/
theorem differential (j : Fin (n+2)) :
    (∑ i, fderiv ℝ (q i j) x (b i)) =
      -((-1 : ℝ)^j.val) * extDeriv α x (b ∘ j.succAbove) := by
  rw [Fin.sum_univ_succAbove _ j, (h.diag j).fderiv_eq, fderiv_fun_const,
    Pi.zero_apply, zero_apply, zero_add, extDeriv_apply ha, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : q (j.succAbove k) j =ᶠ[𝓝 x]
      (-((-1 : ℝ) ^ j.val) * (-1 : ℝ) ^ k.val) •
        (fun y => α y ((b ∘ j.succAbove) ∘ k.succAbove)) := h.entry j k
  rw [he.fderiv_eq, fderiv_const_smul_field]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul, mul_assoc,
    zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

include h ha in
private theorem signs
    (hp : ∀ i j, ContinuousAt (p i j) x)
    (hn : ∃ i j, p i j x ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, (∀ i j, p i j y = q i j y) ∨ (∀ i j, p i j y = -q i j y)) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ᶠ y in 𝓝 x, ∀ i j, p i j y = a * q i j y := by
  obtain ⟨i,j,hij⟩ := hn
  have hc := h.continuous ha i j
  by_cases he : p i j x = q i j x
  · refine ⟨1,one_ne_zero,?_⟩
    have hne : (fun y => p i j y + q i j y) x ≠ 0 := by
      change p i j x + q i j x ≠ 0
      rw [← he]
      exact fun hz => hij (by linarith)
    filter_upwards [hs, ((hp i j).add hc).eventually_ne hne] with y hy hn
    rcases hy with ha | ha
    · exact fun r t => (ha r t).trans (one_mul _).symm
    exact (hn (by rw [Pi.add_apply, ha i j, neg_add_cancel])).elim
  · refine ⟨-1,neg_ne_zero.mpr one_ne_zero,?_⟩
    have hne := sub_ne_zero.mpr he
    filter_upwards [hs, ((hp i j).sub hc).eventually_ne hne] with y hy hn
    rcases hy with ha | ha
    · exact (hn (sub_eq_zero.mpr (ha i j))).elim
    exact fun r t => (ha r t).trans (neg_one_mul _).symm

include h ha in
/-- A continuous orientation of the complementary coefficients does
not affect the vanishing of their divergence. -/
theorem closed (hp : ∀ i j, ContinuousAt (p i j) x)
    (hn : ∃ i j, p i j x ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, (∀ i j, p i j y = q i j y) ∨ (∀ i j, p i j y = -q i j y))
    (hd : extDeriv α x = 0) (j : Fin (n+2)) :
    ∑ i, fderiv ℝ (p i j) x (b i) = 0 := by
  obtain ⟨a,_,hₐ⟩ := h.signs ha hp hn hs
  have he (i) : p i j =ᶠ[𝓝 x] a • q i j := hₐ.mono fun _ hy => hy i j
  have hf (i) := (he i).fderiv_eq (𝕜 := ℝ)
  simp_rw [hf, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    smul_eq_mul, ← Finset.mul_sum, h.differential ha j, hd]
  simp

end ComplementAt
end NonlinearBKNMorphism.Bochner
