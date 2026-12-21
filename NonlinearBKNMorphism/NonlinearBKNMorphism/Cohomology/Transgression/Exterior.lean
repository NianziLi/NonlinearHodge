import NonlinearBKNMorphism.Cohomology.Transgression.Prime
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Exterior-power density for transgression

Restrict to the two real horizontal lifts and the vertical tangent
space. In the adapted coframe all mixed terms vanish by normality.
The exterior power contributes exactly k+1 copies of the horizontal
coefficient. The proof works for k = 0, with vertical volume 1.
-/

noncomputable section

open MeasureTheory

namespace NonlinearBKNMorphism.Transgression

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {k : ℕ}

local notation "ιₑ" => ExteriorAlgebra.ι ℝ

def pair (x y : W) : ExteriorAlgebra ℝ W := ιₑ x * ιₑ y

def volumeForm (x y : Fin k → W) : ExteriorAlgebra ℝ W := ∑ i, pair (x i) (y i)

private lemma anticommute (x y : W) : ιₑ x * ιₑ y = -(ιₑ y * ιₑ x) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)

private lemma vector_pair (x y z : W) : Commute (ιₑ x) (pair y z) := by
  change ιₑ x * (ιₑ y * ιₑ z) = ιₑ y * ιₑ z * ιₑ x
  rw [← mul_assoc, anticommute x y, neg_mul, mul_assoc, anticommute x z,
    mul_neg, neg_neg, mul_assoc]

private lemma square_pair (x y : W) : pair x y * pair x y = 0 := by
  unfold pair
  rw [mul_assoc, ← mul_assoc (ιₑ y) (ιₑ x), anticommute y x,
    neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, ExteriorAlgebra.ι_sq_zero,
    zero_mul, zero_mul, neg_zero]

private lemma pair_sum (a b : W) (x y : Fin k → W) :
    Commute (pair a b) (volumeForm x y) :=
  Commute.sum_right Finset.univ _ _ fun i _ =>
    (vector_pair a (x i) (y i)).mul_left (vector_pair b (x i) (y i))

private lemma horizontal_power {R : Type*} [Ring R] {p v : R}
    (hc : Commute p v) (hz : p * p = 0) (n : ℕ) :
    (p + v) ^ (n+1) = v ^ (n+1) + (n+1) • (p * v ^ n) := by
  induction n with
  | zero => simp [add_comm]
  | succ n ih =>
    rw [pow_succ' (p+v) (n+1), ih, mul_add, add_mul, mul_smul_comm, add_mul,
      ← mul_assoc p p, hz, zero_mul, zero_add, ← mul_assoc v p, hc.symm.eq,
      mul_assoc p v, ← pow_succ' v n, ← pow_succ' v (n+1), add_smul (n+1) 1, one_smul]
    ac_rfl

theorem vertical_rank (x y : Fin k → W) : (volumeForm x y) ^ (k+1) = 0 := by
  induction k with
  | zero => simp [volumeForm]
  | succ k ih =>
    have e : volumeForm x y =
        pair (x 0) (y 0) + volumeForm (fun i : Fin k => x i.succ) (fun i => y i.succ) :=
      Fin.sum_univ_succ _
    rw [e, horizontal_power (pair_sum _ _ _ _) (square_pair _ _), pow_succ _ (k+1), ih,
      zero_mul, mul_zero, smul_zero, add_zero]

theorem normalized_power (x y : Fin k → W) (a b : W) (r : ℝ) :
    ((k : ℝ) + 1)⁻¹ • ((r • pair a b + volumeForm x y) ^ (k+1)) =
      r • (pair a b * volumeForm x y ^ k) := by
  have hr : (r • pair a b) * (r • pair a b) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, square_pair, smul_zero, smul_zero]
  have hn : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [horizontal_power ((pair_sum a b x y).smul_left r) hr, vertical_rank, zero_add,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one, inv_smul_smul₀ hn, smul_mul_assoc]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Expansion of the restricted form. The vectors e, Ie form the vertical
unitary frame, x, y are the corresponding covectors and a, b are dual
to the orthogonal lifts. H is the original horizontal coefficient. -/
def liftedForm (x y : Fin k → W) (a b : W) (e : Fin k → E)
    (A B : E) (H : ℝ) : ExteriorAlgebra ℝ W :=
  (symp A B + H) • pair a b + volumeForm x y +
  ∑ i, (symp A (e i) • pair a (x i) + symp A (Complex.I • e i) • pair a (y i) +
        symp B (e i) • pair b (x i) + symp B (Complex.I • e i) • pair b (y i))

theorem orthogonal_power (x y : Fin k → W) (a b : W) (e : Fin k → E)
    {F : Submodule ℂ E} (he : ∀ i, e i ∈ F)
    {A B : E} (hA : A ∈ Fᗮ) (hB : B ∈ Fᗮ) (H : ℝ) :
    ((k : ℝ) + 1)⁻¹ • (liftedForm x y a b e A B H ^ (k+1)) =
      (symp A B + H) • (pair a b * volumeForm x y ^ k) := by
  have aux {u : E} (hu : u ∈ Fᗮ) (i : Fin k) :
      symp u (e i) = 0 ∧ symp u (Complex.I • e i) = 0 := by
    have h : inner ℂ u (e i) = 0 := (Submodule.mem_orthogonal' F u).mp hu _ (he i)
    simp [symp, inner_smul_right, h]
  simp only [liftedForm, (aux hA _).1, (aux hA _).2, (aux hB _).1, (aux hB _).2,
    zero_smul, add_zero, Finset.sum_const_zero]
  exact normalized_power _ _ _ _ _

/-- Pairing against a normalized top-degree frame gives the density
used in the Bochner integral defining transgressedCoefficient. -/
theorem transgressedCoefficient_eq_exterior {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (c : Y → Components E) (H : Y → ℝ) (ζ : ℝ) (F : Y → Submodule ℂ E)
    (x y : Fin k → W) (a b : W) (e : Y → Fin k → E) (he : ∀ s i, e s i ∈ F s)
    (hA : ∀ s, realA (c s) ∈ (F s)ᗮ) (hB : ∀ s, imagA (c s) ∈ (F s)ᗮ)
    (eval : ExteriorAlgebra ℝ W →ₗ[ℝ] ℝ) (hnorm : eval (pair a b * volumeForm x y ^ k) = 1) :
    transgressedCoefficient ν c H ζ =
      (∫ s, eval (((k : ℝ) + 1)⁻¹ •
        (liftedForm x y a b (e s) (realA (c s)) (imagA (c s)) (H s) ^ (k+1))) ∂ν) -
      (∫ _ : Y, ζ ∂ν) := by
  unfold transgressedCoefficient
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  rw [orthogonal_power x y a b (e s) (he s) (hA s) (hB s), map_smul, hnorm,
      smul_eq_mul, mul_one]


/-- All matrix entries of the vertical block in e, Ie, including the
off-diagonal terms. -/
def verticalBlock (x y : Fin k → W) (e : Fin k → E) : ExteriorAlgebra ℝ W :=
  (∑ i, symp (e i) (Complex.I • e i) • pair (x i) (y i)) +
  ∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
    (symp (e i) (e j) • pair (x i) (x j) +
     symp (e i) (Complex.I • e j) • pair (x i) (y j) +
     symp (Complex.I • e i) (e j) • pair (y i) (x j) +
     symp (Complex.I • e i) (Complex.I • e j) • pair (y i) (y j))

theorem verticalBlock_orthonormal (x y : Fin k → W) {e : Fin k → E}
    (ho : Orthonormal ℂ e) : verticalBlock x y e = volumeForm x y := by
  have hv : ∀ i, symp (e i) (Complex.I • e i) = 1 := by
    intro i
    rw [symp_I, orthonormal_iff_ite.mp ho]
    simp
  unfold verticalBlock
  simp only [hv, one_smul]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_)
  have ne : i ≠ j := (Finset.mem_filter.mp hj).2.ne
  simp [symp, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp ho, ne]

/-- Replace the unit vertical block by its full matrix of pairings.
The base correction is absorbed in the horizontal pair. -/
def correctedLift (x y : Fin k → W) (a b : W) (e : Fin k → E)
    (A B : E) (H ζ : ℝ) : ExteriorAlgebra ℝ W :=
  (symp A B + H - ζ) • pair a b + verticalBlock x y e +
  ∑ i, (symp A (e i) • pair a (x i) + symp A (Complex.I • e i) • pair a (y i) +
        symp B (e i) • pair b (x i) + symp B (Complex.I • e i) • pair b (y i))

theorem corrected_power (x y : Fin k → W) (a b : W) {e : Fin k → E}
    (ho : Orthonormal ℂ e) {F : Submodule ℂ E} (he : ∀ i, e i ∈ F)
    {A B : E} (hA : A ∈ Fᗮ) (hB : B ∈ Fᗮ) (H ζ : ℝ) :
    ((k : ℝ) + 1)⁻¹ • (correctedLift x y a b e A B H ζ ^ (k+1)) =
      (symp A B + H - ζ) • (pair a b * volumeForm x y ^ k) := by
  unfold correctedLift
  rw [verticalBlock_orthonormal x y ho, add_sub_assoc]
  exact orthogonal_power x y a b e he hA hB (H-ζ)

/-- The form trace of Theorem 5.32 is the sum of the normalized
pushforwards, now using the corrected exterior power from Definition
5.30. The top-degree functional is normalized against the fiber volume
in the chosen coframe. -/
theorem formTrace_eq_corrected_power {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [FiniteDimensional ℂ E] {n : ℕ} {c : Y → Fin n → Components E}
    (P : ∀ i, PrimeDirection ν (fun s => c s i))
    (x y : Fin k → W) (a b : W) (e : Fin n → Y → Fin k → E)
    (ho : ∀ i s, Orthonormal ℂ (e i s))
    (he : ∀ i s j, e i s j ∈ (P i).F s)
    (hA : ∀ i s, realA (c s i) ∈ ((P i).F s)ᗮ)
    (hB : ∀ i s, imagA (c s i) ∈ ((P i).F s)ᗮ)
    (eval : ExteriorAlgebra ℝ W →ₗ[ℝ] ℝ) (hnorm : eval (pair a b * volumeForm x y ^ k) = 1) :
    formTrace P =
      ∑ i, ∫ s, eval (((k : ℝ) + 1)⁻¹ • (correctedLift x y a b (e i s)
        (realA (c s i)) (imagA (c s i)) ((P i).H s) (P i).ζ ^ (k+1))) ∂ν := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold transgressedCoefficient
  rw [← integral_sub (P i).hH (P i).hζ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  rw [corrected_power x y a b (ho i s) (he i s) (hA i s) (hB i s), map_smul,
    hnorm, smul_eq_mul, mul_one]

end NonlinearBKNMorphism.Transgression
