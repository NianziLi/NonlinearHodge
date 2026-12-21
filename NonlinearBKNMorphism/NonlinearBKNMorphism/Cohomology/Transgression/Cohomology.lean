import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Degree-two pushforwards and normalization (§§5.4–5.5)

Calculations in even cohomology, once a pullback, a Gysin map, and the
vertical degree bound are available. The assumptions are explicitly stated
on powers below the fiber dimension. Neither the binomial truncation nor
the invariance of the normalized class is an input.
-/

noncomputable section

namespace NonlinearBKNMorphism.Transgression

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B]

/-- Projection formula for even classes. -/
def ProjectionFormula (pull : B →ₐ[ℝ] A) (push : A →ₗ[ℝ] B) : Prop :=
  ∀ (a : A) (b : B), push (a * pull b) = push a * b

/-- No term with fewer than k fiber factors survives integration. -/
def BelowFiberDegree (push : A →ₗ[ℝ] B) (k : ℕ) (a : A) : Prop :=
  ∀ j < k, push (a ^ j) = 0

variable {pull : B →ₐ[ℝ] A} {push : A →ₗ[ℝ] B} {k : ℕ} {a : A}

/-- Changing the horizontal part leaves the fiber volume unchanged. -/
theorem push_volume_add_pull (hp : ProjectionFormula pull push)
    (hl : BelowFiberDegree push k a) (b : B) :
    push ((a + pull b) ^ k) = push (a ^ k) := by
  rw [add_pow, Finset.sum_range_succ, map_add, map_sum]
  have h : ∀ j ∈ Finset.range k,
      push (a ^ j * pull b ^ (k - j) * (k.choose j : A)) = 0 := by
    intro j hj
    rw [← map_pow, mul_assoc, ← map_natCast pull, ← map_mul, hp,
      hl j (Finset.mem_range.mp hj), zero_mul]
  rw [Finset.sum_eq_zero h]
  simp

/-- In degree 2k+2 exactly one horizontal factor can contribute in
addition to the unshifted term. The coefficient here is k+1. -/
theorem push_next_add_pull (hp : ProjectionFormula pull push)
    (hl : BelowFiberDegree push k a) (b : B) :
    push ((a + pull b) ^ (k+1)) =
      push (a ^ (k+1)) + (k+1 : ℝ) • (push (a ^ k) * b) := by
  rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ, map_add, map_add, map_sum]
  have h : ∀ j ∈ Finset.range k,
      push (a ^ j * pull b ^ (k+1 - j) * ((k+1).choose j : A)) = 0 := by
    intro j hj
    rw [← map_pow, mul_assoc, ← map_natCast pull, ← map_mul, hp,
      hl j (Finset.mem_range.mp hj), zero_mul]
  rw [Finset.sum_eq_zero h]
  simp only [zero_add, Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right,
    tsub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
  rw [← map_natCast pull, mul_assoc, ← map_mul, hp, add_comm, Algebra.smul_def]
  simp only [map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
  ring

/-- The class of the transgressed two-form, with its base correction. -/
def transgressedClass (push : A →ₗ[ℝ] B) (k : ℕ) (a : A) (ζ : B) : B :=
  (k+1 : ℝ)⁻¹ • push (a ^ (k+1)) - push (a ^ k) * ζ

theorem transgressedClass_eq_push (hp : ProjectionFormula pull push)
    (hl : BelowFiberDegree push k a) (ζ : B) :
    transgressedClass push k a ζ =
      (k+1 : ℝ)⁻¹ • push ((a - pull ζ) ^ (k+1)) := by
  have hn : (k+1 : ℝ) ≠ 0 := by positivity
  rw [transgressedClass, sub_eq_add_neg a, ← map_neg, push_next_add_pull hp hl, smul_add,
    inv_smul_smul₀ hn, mul_neg, sub_eq_add_neg]

/-- The first cohomological assertion for any linear pairing on the base,
e.g. wedging with a closed form and integrating. -/
theorem transgressed_degree_cohomology (hp : ProjectionFormula pull push)
    {a₀ a₁ : A} {ζ₀ ζ₁ : B} (h₀ : BelowFiberDegree push k a₀)
    (h₁ : BelowFiberDegree push k a₁) (h : a₀ - pull ζ₀ = a₁ - pull ζ₁)
    (pair : B →ₗ[ℝ] ℝ) :
    pair (transgressedClass push k a₀ ζ₀) = pair (transgressedClass push k a₁ ζ₁) := by
  rw [transgressedClass_eq_push hp h₀, transgressedClass_eq_push hp h₁, h]

/-- The mean-zero correction of a coupling class, for fiber volume v. -/
def meanCorrection (push : A →ₗ[ℝ] B) (k : ℕ) (a : A) (v : ℝ) : B :=
  ((k+1 : ℝ) * v)⁻¹ • push (a ^ (k+1))

theorem meanCorrection_add_pull (hp : ProjectionFormula pull push)
    (hl : BelowFiberDegree push k a) {v : ℝ} (hv : v ≠ 0)
    (hvol : push (a ^ k) = v • (1 : B)) (b : B) :
    meanCorrection push k (a + pull b) v = meanCorrection push k a v + b := by
  have hn : (k+1 : ℝ) * v ≠ 0 := mul_ne_zero (by positivity) hv
  rw [meanCorrection, meanCorrection, push_next_add_pull hp hl, hvol, smul_mul_assoc,
    one_mul, smul_smul, smul_add, inv_smul_smul₀ hn]

/-- The corrected class is unchanged on adding a base class. -/
theorem normalized_class_add_pull (hp : ProjectionFormula pull push)
    (hl : BelowFiberDegree push k a) {v : ℝ} (hv : v ≠ 0)
    (hvol : push (a ^ k) = v • (1 : B)) (b : B) :
    a + pull b - pull (meanCorrection push k (a + pull b) v) =
      a - pull (meanCorrection push k a v) := by
  rw [meanCorrection_add_pull hp hl hv hvol, map_add, add_sub_add_right_eq_sub]

/-- Pulling back along a sub-fibration preserves the equality of normalized
classes. Here inc is the immersion pullback and base is the projection pullback. -/
theorem transgressed_degree_mean_zero {C : Type*} [CommRing C] [Algebra ℝ C]
    (hp : ProjectionFormula pull push) (hl : BelowFiberDegree push k a)
    {v : ℝ} (hv : v ≠ 0) (hvol : push (a ^ k) = v • (1 : B)) (b : B)
    (inc : A →ₐ[ℝ] C) (base : B →ₐ[ℝ] C) (comm : ∀ x, inc (pull x) = base x)
    {π : C →ₗ[ℝ] B} (hπ : ProjectionFormula base π) {r : ℕ}
    (h₀ : BelowFiberDegree π r (inc a))
    (h₁ : BelowFiberDegree π r (inc (a + pull b))) (pair : B →ₗ[ℝ] ℝ) :
    pair (transgressedClass π r (inc a) (meanCorrection push k a v)) =
    pair (transgressedClass π r (inc (a + pull b)) (meanCorrection push k (a + pull b) v)) := by
  apply transgressed_degree_cohomology hπ h₀ h₁
  simpa only [map_sub, comm] using congrArg inc (normalized_class_add_pull hp hl hv hvol b).symm

/-! ## Projective bundles and split powers -/

/-- Apply the Gysin map to the top Chern relation of the rank k quotient.
The convention is projectivization of lines. -/
theorem projective_push_top (hp : ProjectionFormula pull push)
    {ξ : A} (hl : BelowFiberDegree push k ξ)
    (hvol : push (ξ ^ k) = 1) (c : ℕ → B)
    (hchern : ξ ^ (k+1) + (∑ j ∈ Finset.range (k+1), ξ ^ j * pull (c (k+1-j))) = 0) :
    push (ξ ^ (k+1)) = -c 1 := by
  have e := congrArg push hchern
  rw [map_add, map_zero, Finset.sum_range_succ, map_add, map_sum] at e
  have h : ∀ j ∈ Finset.range k, push (ξ ^ j * pull (c (k+1-j))) = 0 := by
    intro j hj
    rw [hp, hl j (Finset.mem_range.mp hj), zero_mul]
  rw [Finset.sum_eq_zero h, zero_add, hp, hvol, one_mul, Nat.add_sub_cancel_left] at e
  exact eq_neg_of_add_eq_zero_left e

/-- Projective transgressed degree, as a consequence of the Chern
relation and the unit fiber integral in the even cohomology ring. -/
theorem projective_transgressed_degree (hp : ProjectionFormula pull push)
    {ξ : A} (hl : BelowFiberDegree push k ξ)
    (hvol : push (ξ ^ k) = 1) (c : ℕ → B)
    (hchern : ξ ^ (k+1) + (∑ j ∈ Finset.range (k+1), ξ ^ j * pull (c (k+1-j))) = 0)
    (m : ℕ) (cE : B) (pair : B →ₗ[ℝ] ℝ) :
    pair (transgressedClass push k ξ (-((m : ℝ)⁻¹ • cE))) =
      pair cE / m - pair (c 1) / (k+1) := by
  rw [transgressedClass, projective_push_top hp hl hvol c hchern, hvol, one_mul, map_sub,
    map_smul, map_neg, map_neg, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The split power expansion for a vertical two-form v of rank 2k.
The two vanishing hypotheses come respectively from the target degree
of fiber integration and from the rank of the vertical form. -/
theorem push_split_power (hp : ProjectionFormula pull push)
    {v : A} (hl : BelowFiberDegree push k v) (hv : v ^ (k+1) = 0)
    {p : ℕ} (hle : k ≤ p) (ω : B) (l : ℝ) :
    push ((v + pull (l • ω)) ^ p) =
      ((p.choose k : ℝ) * l ^ (p-k)) • (push (v ^ k) * ω ^ (p-k)) := by
  rw [add_pow, map_sum, Finset.sum_eq_single k]
  · rw [← map_pow, mul_assoc, ← map_natCast pull, ← map_mul, hp,
        smul_pow, Algebra.smul_def, Algebra.smul_def]
    simp only [map_mul, map_natCast]
    ring
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with he | he
    · rw [← map_pow, mul_assoc, ← map_natCast pull, ← map_mul, hp, hl j he, zero_mul]
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ j from he)
      rw [hd, pow_add, hv, zero_mul, zero_mul, zero_mul, map_zero]
  · exact fun h => False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))

/-- The base correction in the split metric for any linear evaluation
of the resulting top-degree base form. -/
theorem split_base_correction (hp : ProjectionFormula pull push)
    {v : A} (hl : BelowFiberDegree push k v) (hv : v ^ (k+1) = 0)
    (hvol : push (v ^ k) = 1) (n : ℕ) (hn : 0 < n)
    (ω ζ : B) (l : ℝ) (eval : B →ₗ[ℝ] ℝ) :
    eval (push ((v + pull (l • ω)) ^ (n+k-1) * pull ζ)) =
      ((n+k-1).choose k : ℝ) * l ^ (n-1) * eval (ω ^ (n-1) * ζ) := by
  rw [hp, push_split_power hp hl hv (by omega), hvol, one_mul,
    show n+k-1-k = n-1 by omega, smul_mul_assoc, map_smul, smul_eq_mul]


/-- Identity cancelling the curvature terms between the two volume
normalizations, including the boundary cases k = 0 and n = 1. -/
theorem split_binomial (n k : ℕ) (hn : 0 < n) :
    ((n : ℝ) + k) * ((n+k-1).choose k : ℝ) = (n : ℝ) * ((n+k).choose k : ℝ) := by
  have h := Nat.choose_mul_succ_eq (n+k-1) k
  rw [Nat.sub_add_cancel (by omega), Nat.add_sub_cancel] at h
  rw [mul_comm, mul_comm (n : ℝ)]
  exact_mod_cast h

/-- The split metric formula follows from the two integrated identities,
volume expansion, and inverse metric scaling. Here E and C denote the
integrated base energy difference and curvature correction respectively.
Neither degree is assumed to be proportional to the other. -/
theorem combined_transgressed_degree (n k : ℕ) (hn : 0 < n)
    {l : ℝ} (hl : 0 < l) {E C D T : ℝ}
    (hbase : E = n * T + n * C)
    (hsplit : ((n+k).choose k : ℝ) * l ^ n * (E / l) =
      ((n : ℝ) + k) * D +
        ((n : ℝ) + k) * (((n+k-1).choose k : ℝ) * l ^ (n-1) * C)) :
    D = ((n+k-1).choose k : ℝ) * l ^ (n-1) * T := by
  have hnk : (n : ℝ) + k ≠ 0 := by positivity
  have hpow : l ^ n = l ^ (n-1) * l := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hbase, hpow] at hsplit
  have haux : ((n+k).choose k : ℝ) * (l ^ (n-1) * l) * ((n * T + n * C) / l) =
      ((n : ℝ) + k) * ((n+k-1).choose k : ℝ) * l ^ (n-1) * (T+C) := by
    rw [split_binomial n k hn]
    field_simp
  rw [haux] at hsplit
  apply mul_left_cancel₀ hnk
  linear_combination -hsplit

/-- Exact split projective formula after adding back the base correction.
The horizontal degree cancels even when the Higgs field is nonzero. -/
theorem split_adiabatic_exact (hp : ProjectionFormula pull push)
    {ξ : A} (hl : BelowFiberDegree push k ξ)
    (hvol : push (ξ ^ k) = 1) (c : ℕ → B)
    (hchern : ξ ^ (k+1) + (∑ j ∈ Finset.range (k+1), ξ ^ j * pull (c (k+1-j))) = 0)
    (m : ℕ) (cE : B) (pair : B →ₗ[ℝ] ℝ) (n : ℕ) (hn : 0 < n)
    {l : ℝ} (hlpos : 0 < l) {E C D : ℝ}
    (hbase : E = n * pair (transgressedClass push k ξ (-((m : ℝ)⁻¹ • cE))) + n * C)
    (hsplit : ((n+k).choose k : ℝ) * l ^ n * (E / l) =
      ((n : ℝ) + k) * (D - ((n+k-1).choose k : ℝ) * l ^ (n-1) * pair (-((m : ℝ)⁻¹ • cE))) +
        ((n : ℝ) + k) * (((n+k-1).choose k : ℝ) * l ^ (n-1) * C)) :
    D = -l ^ (n-1) / (k+1) * ((n+k-1).choose k : ℝ) * pair (c 1) := by
  have h := combined_transgressed_degree n k hn hlpos hbase hsplit
  rw [projective_transgressed_degree hp hl hvol c hchern, map_neg, map_smul,
    smul_eq_mul] at h
  linear_combination h

end NonlinearBKNMorphism.Transgression
