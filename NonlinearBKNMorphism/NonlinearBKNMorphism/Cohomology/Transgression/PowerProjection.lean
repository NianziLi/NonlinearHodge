import NonlinearBKNMorphism.Analysis.Bochner.ExteriorIntrinsic

/-!
# Projection of exterior powers

Subtracting a pullback from a two-form leaves its vertical powers
unchanged. On two lifts followed by vertical vectors, the pullback
can occupy only the first two positions. The divided difference of
the powers counts the possible positions of that factor.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Coupling ExteriorAlgebra

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {d k : ℕ}

theorem degreeTwo_sub (α β : TwoForm E) :
    degreeTwo (α - β) = degreeTwo α - degreeTwo β := by
  have he : Graphs.Hamiltonian.bilinear (α - β) =
      Graphs.Hamiltonian.bilinear α - Graphs.Hamiltonian.bilinear β := by
    ext v w
    rfl
  simp only [degreeTwo, he, LinearMap.sub_apply, smul_sub, map_sub, mul_sub,
    Finset.sum_sub_distrib]

theorem degreeTwo_commute (α β : TwoForm E) : Commute (degreeTwo α) (degreeTwo β) := by
  have h (u v w : Module.Dual ℝ E) : Commute (ι ℝ u) (ι ℝ v * ι ℝ w) := by
    change ι ℝ u * (ι ℝ v * ι ℝ w) = ι ℝ v * ι ℝ w * ι ℝ u
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left (ι_add_mul_swap u v), neg_mul,
      mul_assoc, eq_neg_of_add_eq_zero_left (ι_add_mul_swap u w), mul_neg, neg_neg, mul_assoc]
  obtain ⟨m, l, r, ha⟩ := degreeTwo_pairs α
  obtain ⟨n, f, g, hb⟩ := degreeTwo_pairs β
  rw [ha, hb]
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
    (h (l i) (f j) (g j)).mul_left (h (r i) (f j) (g j))

omit [FiniteDimensional ℝ E] in
private theorem pull_apply (ζ : TwoForm B) (D : E →L[ℝ] B) (a b : E) :
    ζ.compContinuousLinearMap D ![a, b] = ζ ![D a, D b] := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem pull_zero_left (ζ : TwoForm B) (b : B) : ζ ![0, b] = 0 :=
  ζ.map_coord_zero 0 rfl

private theorem pull_zero_right (ζ : TwoForm B) (a : B) : ζ ![a, 0] = 0 :=
  ζ.map_coord_zero 1 rfl

private theorem pull_mul_vertical (ζ : TwoForm B) (D : E →L[ℝ] B)
    (v : Fin (d+2) → E) (hv : ∀ i, D (v i) = 0) (G : ExteriorAlgebra ℝ (Module.Dual ℝ E)) :
    wedgeEval v (degreeTwo (ζ.compContinuousLinearMap D) * G) = 0 := by
  rw [wedgeEval_two_mul _ _ _ (degreeTwo_pairs _)]
  simp only [degreeTwo_apply, pull_apply, hv, pull_zero_left, mul_zero, zero_mul, Finset.sum_const_zero]

private theorem pull_mul_lifted (ζ : TwoForm B) (D : E →L[ℝ] B)
    (v : Fin d → E) (hv : ∀ i, D (v i) = 0) (a b : E) (G : ExteriorAlgebra ℝ (Module.Dual ℝ E)) :
    wedgeEval (Fin.cons a (Fin.cons b v)) (degreeTwo (ζ.compContinuousLinearMap D) * G) =
      ζ ![D a, D b] * wedgeEval v G := by
  let z : Fin (d+2) → E := Fin.cons a (Fin.cons b v)
  let T (i : Fin (d+2)) (j : Fin (d+1)) :=
    ((-1 : ℝ) ^ (i : ℕ) * (-1) ^ (j : ℕ) / 2) *
      ζ ![D (z i), D (z (i.succAbove j))] * wedgeEval ((z ∘ i.succAbove) ∘ j.succAbove) G
  have h0 (j : Fin d) : T 0 j.succ = 0 := by
    simp [T, z, hv, pull_zero_right]
  have h1 (j : Fin d) : T (Fin.succ 0) j.succ = 0 := by
    simp [T, z, hv, pull_zero_right]
  have hi (i : Fin d) (j : Fin (d+1)) : T i.succ.succ j = 0 := by
    simp [T, z, hv, pull_zero_left]
  have hsum : (∑ i, ∑ j, T i j) = T 0 0 + T (Fin.succ 0) 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i : Fin (d+1) => ∑ j, T i.succ j),
      Fin.sum_univ_succ (T 0), Fin.sum_univ_succ (T (Fin.succ 0))]
    simp only [h0, h1, hi, Finset.sum_const_zero, add_zero]
  have e0 : (z ∘ (0 : Fin (d+2)).succAbove) ∘ (0 : Fin (d+1)).succAbove = v := by
    funext j
    simp [z]
  have e1 : (z ∘ (1 : Fin (d+2)).succAbove) ∘ (0 : Fin (d+1)).succAbove = v := by
    funext j
    simp [z]
  rw [wedgeEval_two_mul _ _ _ (degreeTwo_pairs _)]
  simp only [degreeTwo_apply, pull_apply]
  change (∑ i, ∑ j, T i j) = _
  rw [hsum]
  simp only [T, Fin.succ_zero_eq_one, e0, e1, Fin.succAbove_zero_apply, Fin.one_succAbove_zero]
  simp [z, swap_two ζ (D b) (D a)]
  ring

private theorem vertical_mul (α : TwoForm E) (ζ : TwoForm B) (D : E →L[ℝ] B)
    (G H : ExteriorAlgebra ℝ (Module.Dual ℝ E)) (c : ℝ)
    (h : ∀ u : Fin d → E, (∀ i, D (u i) = 0) → wedgeEval u G = c * wedgeEval u H)
    (v : Fin (d+2) → E) (hv : ∀ i, D (v i) = 0) :
    wedgeEval v (degreeTwo (α - ζ.compContinuousLinearMap D) * G) =
      c * wedgeEval v (degreeTwo α * H) := by
  rw [degreeTwo_sub, sub_mul, map_sub, pull_mul_vertical ζ D v hv, sub_zero,
    wedgeEval_two_mul _ _ _ (degreeTwo_pairs _), wedgeEval_two_mul _ _ _ (degreeTwo_pairs _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h ((v ∘ i.succAbove) ∘ j.succAbove) (fun l => hv (i.succAbove (j.succAbove l))),
    mul_left_comm]

/-- Factor the difference of the two powers. The coefficient is built
recursively, keeping track of its value on vertical vectors. -/
private theorem power_difference (α : TwoForm E) (ζ : TwoForm B) (D : E →L[ℝ] B) (k : ℕ) :
    ∃ G : ExteriorAlgebra ℝ (Module.Dual ℝ E),
      degreeTwo α ^ (k+1) - degreeTwo (α - ζ.compContinuousLinearMap D) ^ (k+1) =
        degreeTwo (ζ.compContinuousLinearMap D) * G ∧
      ∀ v : Fin (2*k) → E, (∀ i, D (v i) = 0) →
        wedgeEval v G = ((k : ℝ) + 1) * wedgeEval v (degreeTwo α ^ k) := by
  induction k with
  | zero =>
    refine ⟨1, ?_, fun v _ => ?_⟩
    · rw [pow_one, pow_one, degreeTwo_sub, mul_one, sub_sub_cancel]
    · simp
  | succ k ih =>
    obtain ⟨G, he, hg⟩ := ih
    let P := ζ.compContinuousLinearMap D
    refine ⟨degreeTwo (α - P) * G + degreeTwo α ^ (k+1), ?_, ?_⟩
    · rw [pow_succ' _ (k+1), pow_succ' _ (k+1), mul_add,
        ← mul_assoc (degreeTwo P) (degreeTwo (α - P)),
        ← (degreeTwo_commute (α - P) P).eq, mul_assoc (degreeTwo (α - P)) (degreeTwo P),
        ← he, mul_sub, degreeTwo_sub]
      simp only [sub_mul]
      abel
    · intro v hv
      rw [map_add, vertical_mul (d := 2*k) α ζ D G _ _ hg v hv, ← pow_succ',
        Nat.cast_succ]
      ring

/-- Subtracting a pullback leaves the restriction of every exterior
power to the vertical space unchanged. -/
theorem vertical_power_sub (α : TwoForm E) (ζ : TwoForm B) (D : E →L[ℝ] B)
    (v : Fin (2*k) → E) (hv : ∀ i, D (v i) = 0) :
    exteriorPower k (α - ζ.compContinuousLinearMap D) v = exteriorPower k α v := by
  rw [exteriorPower_apply, exteriorPower_apply]
  cases k with
  | zero => simp only [pow_zero]
  | succ k =>
    obtain ⟨G, he, _⟩ := power_difference α ζ D k
    have h := congrArg (wedgeEval v) he
    rw [map_sub, pull_mul_vertical (d := 2*k) ζ D v hv] at h
    exact (sub_eq_zero.mp h).symm

/-- With two additional vectors, the only correction is the base
two-form times the vertical power, with multiplicity k+1. -/
theorem lifted_power_sub (α : TwoForm E) (ζ : TwoForm B) (D : E →L[ℝ] B)
    (v : Fin (2*k) → E) (hv : ∀ i, D (v i) = 0) (a b : E) :
    exteriorPower (k+1) (α - ζ.compContinuousLinearMap D) (Fin.cons a (Fin.cons b v)) =
      exteriorPower (k+1) α (Fin.cons a (Fin.cons b v)) -
        ((k : ℝ) + 1) * ζ ![D a, D b] * exteriorPower k α v := by
  obtain ⟨G, he, hg⟩ := power_difference α ζ D k
  have h := congrArg (wedgeEval (Fin.cons a (Fin.cons b v))) he
  rw [map_sub, pull_mul_lifted ζ D v hv a b G, hg v hv] at h
  rw [exteriorPower_apply, exteriorPower_apply, exteriorPower_apply]
  rw [mul_left_comm, ← mul_assoc] at h
  rw [← h, sub_sub_cancel]

end NonlinearBKNMorphism.Bochner

