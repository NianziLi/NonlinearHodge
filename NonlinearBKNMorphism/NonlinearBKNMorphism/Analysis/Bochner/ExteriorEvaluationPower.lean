import NonlinearBKNMorphism.Analysis.Bochner.ExteriorCofactor

/-!
# Differentiating evaluations of exterior powers

Expand a two-form times an exterior element along two slots. Averaging the
two orders leaves only the alternating coefficient of the two-form. Thus
differentiability of the evaluated coefficients suffices for all powers,
even when their decompositions into simple wedges vary discontinuously.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Filter ExteriorAlgebra
open scoped Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}

theorem wedgeEval_empty (v : Fin 0 → E) : wedgeEval v 1 = 1 := by
  rw [← ιMulti_zero_apply (R := ℝ) (fun _ => (0 : Module.Dual ℝ E)), wedgeEval_multi]
  exact Matrix.det_fin_zero

theorem wedgeEval_pair (a b : E) (l k : Module.Dual ℝ E) :
    wedgeEval ![a, b] (ι ℝ l * ι ℝ k) = l a * k b - l b * k a := by
  have he : ιMulti ℝ 2 ![l, k] = ι ℝ l * ι ℝ k := by
    rw [ιMulti_succ_apply, ιMulti_succ_apply, ιMulti_zero_apply, mul_one]
    rfl
  rw [← he, wedgeEval_multi, Matrix.det_fin_two]
  rfl

private theorem wedgeEval_simple_mul (v : Fin (d+2) → E) (l k : Module.Dual ℝ E)
    (W : ExteriorAlgebra ℝ (Module.Dual ℝ E)) :
    wedgeEval v (ι ℝ l * ι ℝ k * W) =
      ∑ i : Fin (d+2), ∑ j : Fin (d+1),
        ((-1 : ℝ) ^ (i : ℕ) * (-1) ^ (j : ℕ) / 2) *
        wedgeEval ![v i, v (i.succAbove j)] (ι ℝ l * ι ℝ k) *
        wedgeEval ((v ∘ i.succAbove) ∘ j.succAbove) W := by
  have he : wedgeEval v (ι ℝ l * ι ℝ k * W) =
      (wedgeEval v (ι ℝ l * (ι ℝ k * W)) - wedgeEval v (ι ℝ k * (ι ℝ l * W))) / 2 := by
    rw [← mul_assoc, ← mul_assoc (ι ℝ k),
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap k l), neg_mul, map_neg]
    ring
  rw [he]
  conv_lhs => simp only [wedgeEval_ι_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [wedgeEval_pair]
  simp only [Function.comp_apply]
  ring

/-- The ordered-pair expansion counts each unordered pair twice. -/
theorem wedgeEval_two_mul (v : Fin (d+2) → E)
    (U W : ExteriorAlgebra ℝ (Module.Dual ℝ E))
    (hU : ∃ (n : ℕ) (l k : Fin n → Module.Dual ℝ E), U = ∑ i, ι ℝ (l i) * ι ℝ (k i)) :
    wedgeEval v (U * W) =
      ∑ i : Fin (d+2), ∑ j : Fin (d+1),
        ((-1 : ℝ) ^ (i : ℕ) * (-1) ^ (j : ℕ) / 2) *
        wedgeEval ![v i, v (i.succAbove j)] U *
        wedgeEval ((v ∘ i.succAbove) ∘ j.succAbove) W := by
  obtain ⟨n, l, k, rfl⟩ := hU
  simp only [Finset.sum_mul, map_sum, wedgeEval_simple_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Regularity of an exterior power detected by its evaluated two-form.
No differentiability of the moving frame or of the chosen covectors is required. -/
theorem differentiableAt_wedgeEval_pow (R : V → V →L[ℝ] V)
    (U : V → ExteriorAlgebra ℝ (Module.Dual ℝ V)) {x : V}
    (h : ∀ a b, DifferentiableAt ℝ (fun y => wedgeEval ![R y a, R y b] (U y)) x)
    (hU : ∀ᶠ y in 𝓝 x, ∃ (n : ℕ) (l k : Fin n → Module.Dual ℝ V),
      U y = ∑ i, ι ℝ (l i) * ι ℝ (k i))
    (m : ℕ) (v : Fin (2*m) → V) :
    DifferentiableAt ℝ (fun y => wedgeEval (R y ∘ v) (U y ^ m)) x := by
  generalize hd : 2*m = d at v
  induction m generalizing d with
  | zero =>
    rw [Nat.mul_zero] at hd
    subst d
    simp only [pow_zero, wedgeEval_empty]
    exact differentiableAt_const _
  | succ m ih =>
    rw [Nat.mul_succ] at hd
    subst d
    have has : DifferentiableAt ℝ (fun y =>
        ∑ i : Fin (2*m+2), ∑ j : Fin (2*m+1),
          ((-1 : ℝ) ^ (i : ℕ) * (-1) ^ (j : ℕ) / 2) *
          wedgeEval ![R y (v i), R y (v (i.succAbove j))] (U y) *
          wedgeEval (R y ∘ ((v ∘ i.succAbove) ∘ j.succAbove)) (U y ^ m)) x := by
      refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
      apply DifferentiableAt.mul
      · exact (h (v i) (v (i.succAbove j))).const_mul _
      · exact ih (2*m) rfl ((v ∘ i.succAbove) ∘ j.succAbove)
    apply has.congr_of_eventuallyEq
    filter_upwards [hU] with y hy
    rw [pow_succ']
    exact wedgeEval_two_mul (R y ∘ v) (U y) (U y ^ m) hy

end NonlinearBKNMorphism.Bochner

