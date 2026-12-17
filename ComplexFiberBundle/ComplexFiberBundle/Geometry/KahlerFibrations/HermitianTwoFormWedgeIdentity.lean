import Mathlib

noncomputable section
open scoped BigOperators
namespace HermitianTwoForm

private theorem add_squareZero_pow {R : Type*} [Ring R] (x y : R)
    (hc : Commute x y) (hz : x * x = 0) (m : ℕ) :
    (x + y) ^ (m+1) = y ^ (m+1) + (m+1) • (x * y ^ m) := by
  induction m with
  | zero => simp [add_comm]
  | succ m ih =>
    rw [pow_succ' (x+y) (m+1), ih, mul_add, add_mul, mul_smul_comm, add_mul,
        ← mul_assoc x x, hz, zero_mul, zero_add, ← mul_assoc y x, hc.symm.eq,
        mul_assoc x y, ← pow_succ' y m, ← pow_succ' y (m+1), add_smul (m+1) 1, one_smul]
    ac_rfl

private theorem sum_sqzero_pow {n : ℕ} {R : Type*} [Ring R]
    (u : Fin n → R) (hc : ∀ i j, Commute (u i) (u j)) (hz : ∀ i, u i * u i = 0)
    (S : Finset (Fin n)) (m : ℕ) :
    (∑ i ∈ S, u i)^m = m.factorial •
      (∑ s ∈ S.powersetCard m, s.noncommProd u (fun i _ j _ _ => hc i j)) := by
  induction S using Finset.induction_on generalizing m with
  | empty =>
    cases m with
    | zero =>
      simp
      exact (Finset.noncommProd_empty u (fun i _ j _ _ => hc i j)).symm
    | succ m =>
      have h : (∅ : Finset (Fin n)).powersetCard (m+1) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      rw [h]
      simp
  | @insert a S ha ih =>
    cases m with
    | zero =>
      simp
      exact (Finset.noncommProd_empty u (fun i _ j _ _ => hc i j)).symm
    | succ m =>
      have dis : Disjoint (S.powersetCard (m+1))
          ((S.powersetCard m).image (insert a)) := by
        refine Finset.disjoint_left.mpr ?_
        intro t ht h
        obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
        exact ha ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self _ _))
      have inj : Set.InjOn (insert a) (S.powersetCard m : Set (Finset (Fin n))) := by
        intro t ht v hv eq
        have ht' : a ∉ t := fun h => ha ((Finset.mem_powersetCard.mp ht).1 h)
        have hv' : a ∉ v := fun h => ha ((Finset.mem_powersetCard.mp hv).1 h)
        simpa [ht', hv'] using congrArg (fun w : Finset (Fin n) => w.erase a) eq
      have comm : Commute (u a) (∑ i ∈ S, u i) := by
        exact Commute.sum_right S u (u a) (fun i _ => hc a i)
      rw [Finset.sum_insert ha, add_squareZero_pow _ _ comm (hz a), ih (m+1), ih m,
          Finset.powersetCard_succ_insert ha, Finset.sum_union dis, smul_add]
      congr 1
      rw [Nat.factorial_succ, mul_smul, mul_smul_comm, Finset.mul_sum, Finset.sum_image inj]
      congr 2
      refine Finset.sum_congr rfl ?_
      intro t ht
      have ht' : a ∉ t := fun h => ha ((Finset.mem_powersetCard.mp ht).1 h)
      exact (Finset.noncommProd_insert_of_notMem t a u (fun i _ j _ _ => hc i j) ht').symm

theorem pow_divided {n : ℕ} {R : Type*} [Ring R] [Algebra ℝ R]
    (u : Fin n → R) (hc : ∀ i j, Commute (u i) (u j)) (hz : ∀ i, u i * u i = 0)
    (m : ℕ) : (∑ i, u i)^m = (m.factorial : ℝ) •
      (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        s.noncommProd u (fun i _ j _ _ => hc i j)) := by
  rw [sum_sqzero_pow u hc hz, Nat.cast_smul_eq_nsmul]

end HermitianTwoForm
end

namespace HermitianTwoForm
open scoped BigOperators
noncomputable section

theorem sum_complements {n : ℕ} (hn : 2 ≤ n) {R : Type*} [AddCommMonoid R]
    (f : Finset (Fin n) → R) :
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - 2), f s) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), f (Finset.univ \ {i,j}) := by
  rw [Finset.sum_sigma' (σ := fun _ : Fin n => Fin n) Finset.univ
    (fun i => Finset.univ.filter (i < ·)) (fun i j => f (Finset.univ \ {i,j}))]
  symm
  refine Finset.sum_bij (fun a _ => Finset.univ \ {a.1,a.2}) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    have hab : a.1 < a.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_pair hab.ne, Finset.card_univ, Fintype.card_fin]
  · rintro ⟨i,j⟩ hi ⟨k,l⟩ hk h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hi hk
    have he := congrArg (fun s : Finset (Fin n) => Finset.univ \ s) h
    change Finset.univ \ (Finset.univ \ {i,j}) = Finset.univ \ (Finset.univ \ {k,l}) at he
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _),
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] at he
    have hi' : i ∈ ({k,l} : Finset (Fin n)) := by rw [← he]; simp
    have hj' : j ∈ ({k,l} : Finset (Fin n)) := by rw [← he]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj'
    have a : i = k := by omega
    have b : j = l := by omega
    subst k l
    rfl
  · intro s hs
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hs
    have h : (Finset.univ \ s).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin, hcard]
      omega
    obtain ⟨i,j,hne,he⟩ := Finset.card_eq_two.mp h
    rcases lt_or_gt_of_ne hne with hij | hji
    · refine ⟨⟨i,j⟩, ?_, ?_⟩
      · simp [Finset.mem_sigma, hij]
      · change Finset.univ \ {i,j} = s
        rw [← he, Finset.sdiff_sdiff_eq_self hsub]
    · refine ⟨⟨j,i⟩, ?_, ?_⟩
      · simp [Finset.mem_sigma, hji]
      · change Finset.univ \ {j,i} = s
        rw [Finset.pair_comm j i, ← he, Finset.sdiff_sdiff_eq_self hsub]

end
end HermitianTwoForm

noncomputable section

namespace HermitianTwoForm

/-- Squared norm in the orthonormal exterior coframe, with diagonal
pairs separated from the four entries in each off-diagonal block. -/
def normSq {n : ℕ} (a : Fin n → ℝ) (A B C D : Fin n → Fin n → ℝ) : ℝ :=
  (∑ i, a i ^ 2) + ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
    (A i j ^ 2 + B i j ^ 2 + C i j ^ 2 + D i j ^ 2)

private theorem diag_square {n : ℕ} (a : Fin n → ℝ) :
    (∑ i, a i)^2 =
    (∑ i, a i ^ 2) + ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), 2 * (a i * a j) := by
  have cut (i j : Fin n) :
      a i * a j =
      (if i = j then a i ^ 2 else 0) +
      (if i < j then a i * a j else 0) +
      (if j < i then a j * a i else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt]
    · subst j
      simp [sq]
    · simp [h, h.ne', h.not_gt, mul_comm]
  have flip :
      (∑ i : Fin n, ∑ j : Fin n, if j < i then a j * a i else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then a i * a j else 0 :=
    Finset.sum_comm
  calc
    _ = ∑ i, ∑ j, a i * a j := by
      rw [sq, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = _ := by
      conv_lhs => enter [2, i, 2, j]; rw [cut]
      simp only [Finset.sum_add_distrib, flip, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp only [← Finset.mul_sum _ _ (2 : ℝ), Finset.sum_filter]
      ring

theorem sum_identity {n : ℕ} (a : Fin n → ℝ) (A B C D : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        2 * (a i * a j - A i j * D i j + B i j * C i j)) =
    (∑ i, a i)^2 - normSq a A B C D + 2 * normSq 0
      (fun i j => (A i j - D i j) / 2)
      (fun i j => (B i j + C i j) / 2)
      (fun i j => (C i j + B i j) / 2)
      (fun i j => (D i j - A i j) / 2) := by
  rw [diag_square]
  unfold normSq
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, zero_add, add_sub_add_left_eq_sub]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end HermitianTwoForm

end

noncomputable section
namespace HermitianTwoForm

def block {R : Type*} [Ring R] [Algebra ℝ R]
    (x y z w : R) (a b A B C D : ℝ) : R :=
  a • (x*y) + b • (z*w) + A • (x*z) + B • (x*w) + C • (y*z) + D • (y*w)

private theorem block_swap {V : Type*} [AddCommGroup V] [Module ℝ V] (x y : V) :
    ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y =
      -(ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ x) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)

private theorem block_swap_tail {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y : V) (t : ExteriorAlgebra ℝ V) :
    ExteriorAlgebra.ι ℝ x * (ExteriorAlgebra.ι ℝ y * t) =
      -(ExteriorAlgebra.ι ℝ y * (ExteriorAlgebra.ι ℝ x * t)) := by
  rw [← mul_assoc, block_swap, neg_mul, mul_assoc]

private theorem block_repeat_tail {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x : V) (t : ExteriorAlgebra ℝ V) :
    ExteriorAlgebra.ι ℝ x * (ExteriorAlgebra.ι ℝ x * t) = 0 := by
  rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]

theorem block_sq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y z w : V) (a b A B C D : ℝ) :
    block (ExteriorAlgebra.ι ℝ x) (ExteriorAlgebra.ι ℝ y)
          (ExteriorAlgebra.ι ℝ z) (ExteriorAlgebra.ι ℝ w) a b A B C D ^ 2 =
      (2 * (a*b - A*D + B*C)) •
        ((ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y) *
         (ExteriorAlgebra.ι ℝ z * ExteriorAlgebra.ι ℝ w)) := by
  simp only [block, pow_two, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_assoc, ExteriorAlgebra.ι_sq_zero, block_repeat_tail, mul_neg, neg_neg, neg_zero,
    mul_zero, smul_zero, add_zero, zero_add, smul_neg, ← neg_smul,
    block_swap z y, block_swap w y, block_swap w z,
    block_swap_tail y x, block_swap_tail z x, block_swap_tail z y,
    block_swap_tail w x, block_swap_tail w y, block_swap_tail w z]
  simp only [← add_smul]
  congr 1
  ring

end HermitianTwoForm
end

noncomputable section
namespace HermitianTwoForm

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
local notation "ιₑ" => ExteriorAlgebra.ι ℝ

def U (x y : Fin n → W) (i : Fin n) := ιₑ (x i) * ιₑ (y i)

def off (x y : Fin n → W) (A B C D : Fin n → Fin n → ℝ) (i j : Fin n) :=
  A i j • (ιₑ (x i) * ιₑ (x j)) + B i j • (ιₑ (x i) * ιₑ (y j)) +
  C i j • (ιₑ (y i) * ιₑ (x j)) + D i j • (ιₑ (y i) * ιₑ (y j))

def form (x y : Fin n → W) (a : Fin n → ℝ) (A B C D : Fin n → Fin n → ℝ) :
    ExteriorAlgebra ℝ W :=
  (∑ i, a i • U x y i) + ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), off x y A B C D i j

private theorem comm_one (x y z : W) : Commute (ιₑ x) (ιₑ y * ιₑ z) := by
  show ιₑ x * (ιₑ y * ιₑ z) = ιₑ y * ιₑ z * ιₑ x
  rw [block_swap_tail, block_swap x z, mul_neg, neg_neg, mul_assoc]

private theorem comm_two (x y z w : W) : Commute (ιₑ x * ιₑ y) (ιₑ z * ιₑ w) :=
  (comm_one x z w).mul_left (comm_one y z w)

variable (x y : Fin n → W) (a : Fin n → ℝ) (A B C D : Fin n → Fin n → ℝ)
private theorem comm_U (i j : Fin n) : Commute (U x y i) (U x y j) :=
  comm_two _ _ _ _

private theorem sq_U (i : Fin n) : U x y i * U x y i = 0 := by
  unfold U
  rw [mul_assoc, (comm_one (y i) (x i) (y i)).eq, ← mul_assoc, ← mul_assoc,
      ExteriorAlgebra.ι_sq_zero, zero_mul, zero_mul]

private theorem comm_form (v w : W) : Commute (form x y a A B C D) (ιₑ v * ιₑ w) := by
  unfold form off U
  apply Commute.add_left
  · exact Commute.sum_left _ _ _ fun _ _ => (comm_two _ _ _ _).smul_left _
  · refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => ?_
    repeat' first | apply Commute.add_left | apply Commute.smul_left | apply comm_two

def P (s : Finset (Fin n)) :=
  s.noncommProd (U x y) (fun i _ j _ _ => comm_U x y i j)

private theorem factor {s : Finset (Fin n)} {k : Fin n} (hk : k ∈ s) :
    P x y s = U x y k * P x y (s.erase k) :=
  (Finset.mul_noncommProd_erase s hk (U x y) (fun i _ j _ _ => comm_U x y i j)
    (fun i _ j _ _ => comm_U x y i j)).symm

private theorem kill {s : Finset (Fin n)} {k : Fin n} (hk : k ∈ s) :
    ιₑ (x k) * P x y s = 0 ∧ ιₑ (y k) * P x y s = 0 := by
  rw [factor x y hk, U]
  constructor
  · rw [← mul_assoc, block_repeat_tail, zero_mul]
  · rw [← mul_assoc, block_swap_tail, ExteriorAlgebra.ι_sq_zero, mul_zero, neg_zero, zero_mul]

private theorem kill_off {s : Finset (Fin n)} {k l : Fin n} (h : k ∈ s ∨ l ∈ s) :
    off x y A B C D k l * P x y s = 0 := by
  unfold off
  rcases h with h | h
  · have hk (v w : W) (hv : ιₑ v * P x y s = 0) : ιₑ v * ιₑ w * P x y s = 0 := by
      rw [block_swap, neg_mul, mul_assoc, hv, mul_zero, neg_zero]
    obtain ⟨hx,hy⟩ := kill x y h
    simp only [add_mul, smul_mul_assoc, hk _ _ hx, hk _ _ hy, smul_zero, add_zero]
  · obtain ⟨hx,hy⟩ := kill x y h
    simp only [add_mul, smul_mul_assoc, mul_assoc, hx, hy, mul_zero, smul_zero, add_zero]

private theorem keep_two {i j : Fin n} (hij : i < j) :
    form x y a A B C D * P x y (Finset.univ \ {i,j}) =
      block (ιₑ (x i)) (ιₑ (y i)) (ιₑ (x j)) (ιₑ (y j))
        (a i) (a j) (A i j) (B i j) (C i j) (D i j) * P x y (Finset.univ \ {i,j}) := by
  let s := Finset.univ \ {i,j}
  have hs {k : Fin n} (hi : k ≠ i) (hj : k ≠ j) : k ∈ s := by simp [s, hi, hj]
  have hd : (∑ k, a k • U x y k) * P x y s =
      (a i • U x y i + a j • U x y j) * P x y s := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_mul, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_eq_single j (fun k hk hkj => ?_) ?_
    · have hy := (kill x y (hs (Finset.mem_erase.mp hk).1 hkj)).2
      rw [U, smul_mul_assoc, mul_assoc, hy, mul_zero, smul_zero]
    · simp [hij.ne']
  have ho : (∑ k, ∑ l ∈ Finset.univ.filter (k < ·), off x y A B C D k l) * P x y s =
      off x y A B C D i j * P x y s := by
    rw [Finset.sum_mul, Finset.sum_eq_single i, Finset.sum_mul, Finset.sum_eq_single j]
    · intro l hl hlj
      exact kill_off x y A B C D (Or.inr (hs (Finset.mem_filter.mp hl).2.ne' hlj))
    · simp [hij]
    · intro k _ hki
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun l hl => kill_off x y A B C D ?_
      by_cases hkj : k = j
      · subst k
        have hjl := (Finset.mem_filter.mp hl).2
        exact Or.inr (hs (hij.trans hjl).ne' hjl.ne')
      · exact Or.inl (hs hki hkj)
    · simp
  unfold form
  rw [add_mul, hd, ho, ← add_mul]
  simp only [s, U, off, block, add_assoc]

private theorem wedge_term {i j : Fin n} (hij : i < j) :
    form x y a A B C D ^ 2 * P x y (Finset.univ \ {i,j}) =
      (2 * (a i * a j - A i j * D i j + B i j * C i j)) • P x y Finset.univ := by
  let b := block (ιₑ (x i)) (ιₑ (y i)) (ιₑ (x j)) (ιₑ (y j))
      (a i) (a j) (A i j) (B i j) (C i j) (D i j)
  let s := Finset.univ \ {i,j}
  have hc : Commute (form x y a A B C D) b := by
    unfold b block
    repeat' first | apply Commute.add_right | apply Commute.smul_right | apply comm_form
  have hp : form x y a A B C D * P x y s = b * P x y s :=
    keep_two x y a A B C D hij
  have hs : (Finset.univ.erase i).erase j = s := by
    ext k
    simp [s, and_comm]
  have ht : P x y Finset.univ = U x y i * U x y j * P x y s := by
    rw [factor x y (Finset.mem_univ i),
        factor x y (Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩),
        hs, mul_assoc]
  change form x y a A B C D ^ 2 * P x y s = _
  rw [pow_two, mul_assoc, hp, ← mul_assoc, hc.eq, mul_assoc, hp, ← mul_assoc, ← pow_two, ht]
  unfold b
  rw [block_sq, smul_mul_assoc]
  rfl

private theorem power_eq (m : ℕ) :
    (m.factorial : ℝ)⁻¹ • ((∑ i, U x y i)^m) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m, P x y s := by
  rw [pow_divided (U x y) (comm_U x y) (sq_U x y),
      inv_smul_smul₀ (by exact_mod_cast Nat.factorial_ne_zero m : (m.factorial : ℝ) ≠ 0)]
  rfl

theorem coefficient_identity (hn : 2 ≤ n) (x y : Fin n → W) (a : Fin n → ℝ)
    (A B C D : Fin n → Fin n → ℝ) :
    form x y a A B C D ^ 2 * (((n-2).factorial : ℝ)⁻¹ • ((∑ i, U x y i)^(n-2))) =
      ((∑ i, a i)^2 - normSq a A B C D + 2 * normSq 0
        (fun i j => (A i j - D i j) / 2) (fun i j => (B i j + C i j) / 2)
        (fun i j => (C i j + B i j) / 2) (fun i j => (D i j - A i j) / 2)) •
      ((n.factorial : ℝ)⁻¹ • ((∑ i, U x y i)^n)) := by
  have ht : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [power_eq, power_eq, ht, Finset.sum_singleton, sum_complements hn,
      ← sum_identity, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j hj => wedge_term x y a A B C D (Finset.mem_filter.mp hj).2

end HermitianTwoForm
end

noncomputable section
namespace HermitianTwoForm
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The exterior representative of an alternating bilinear map in the interleaved
ordered coframe, with each basis pair appearing once. -/
def exteriorIn (e : OrthonormalBasis (Fin n × Bool) ℝ V)
    (α : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : ExteriorAlgebra ℝ (V →ₗ[ℝ] ℝ) :=
  form (fun i => e.toBasis.coord (i, false)) (fun i => e.toBasis.coord (i, true))
    (fun i => α (e (i, false)) (e (i, true)))
    (fun i j => α (e (i, false)) (e (j, false)))
    (fun i j => α (e (i, false)) (e (j, true)))
    (fun i j => α (e (i, true)) (e (j, false)))
    (fun i j => α (e (i, true)) (e (j, true)))

/-- Squared induced two-form norm, computed in the orthonormal wedge basis. -/
def exteriorNormSq (e : OrthonormalBasis (Fin n × Bool) ℝ V)
    (α : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : ℝ :=
  normSq
    (fun i => α (e (i, false)) (e (i, true)))
    (fun i j => α (e (i, false)) (e (j, false)))
    (fun i j => α (e (i, false)) (e (j, true)))
    (fun i j => α (e (i, true)) (e (j, false)))
    (fun i j => α (e (i, true)) (e (j, true)))

/-- The fundamental form in an adapted orthonormal coframe. -/
theorem exteriorIn_fundamental (e : OrthonormalBasis (Fin n × Bool) ℝ V)
    (J : V →ₗᵢ[ℝ] V) (hJ : ∀ i, J (e (i, false)) = e (i, true))
    (hJJ : ∀ v : V, J (J v) = -v) :
    exteriorIn e ((innerₗ V).comp J.toLinearMap) =
    ∑ i, U (fun k => e.toBasis.coord (k, false)) (fun k => e.toBasis.coord (k, true)) i := by
  have hy (i : Fin n) : J (e (i, true)) = -e (i, false) := by
    rw [← hJ, hJJ]

  unfold exteriorIn form off
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [hJ]
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_filter.mp hj).2.ne
    simp [hJ, hy, e.inner_eq_ite, hij]

/-- In an adapted orthonormal frame the anti-invariant part has zero diagonal
and its off-diagonal blocks are obtained by subtracting the pullback by J. -/
theorem exteriorNormSq_anti (e : OrthonormalBasis (Fin n × Bool) ℝ V)
    (J : V →ₗᵢ[ℝ] V) (hJ : ∀ i, J (e (i, false)) = e (i, true))
    (hJJ : ∀ v : V, J (J v) = -v)
    (α : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hα : α.IsAlt) :
    exteriorNormSq e ((2 : ℝ)⁻¹ • (α - α.compl₁₂ J.toLinearMap J.toLinearMap)) =
    normSq 0
      (fun i j => (α (e (i, false)) (e (j, false)) - α (e (i, true)) (e (j, true))) / 2)
      (fun i j => (α (e (i, false)) (e (j, true)) + α (e (i, true)) (e (j, false))) / 2)
      (fun i j => (α (e (i, true)) (e (j, false)) + α (e (i, false)) (e (j, true))) / 2)
      (fun i j => (α (e (i, true)) (e (j, true)) - α (e (i, false)) (e (j, false))) / 2) := by
  have hy (i : Fin n) : J (e (i, true)) = -e (i, false) := by
    rw [← hJ, hJJ]
  have diag (i : Fin n) : α (e (i, true)) (e (i, false)) =
      -α (e (i, false)) (e (i, true)) := (hα.neg _ _).symm
  unfold exteriorNormSq
  congr 1
  · funext i
    simp [LinearMap.compl₁₂_apply, hJ, hy, diag]
  all_goals
    funext i j
    simp [LinearMap.compl₁₂_apply, hJ, hy, div_eq_mul_inv, mul_comm]

/-- Wedge square of a real two-form on a Hermitian vector space. -/
theorem hermitianTwoFormWedgeIdentity (hn : 2 ≤ n)
    (e : OrthonormalBasis (Fin n × Bool) ℝ V)
    (J : V →ₗᵢ[ℝ] V) (hJ : ∀ i, J (e (i, false)) = e (i, true))
    (hJJ : ∀ v : V, J (J v) = -v)
    (α : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hα : α.IsAlt) :
    let ω := (innerₗ V).comp J.toLinearMap
    let Λα := ∑ i, α (e (i, false)) (J (e (i, false)))
    let αminus := (2 : ℝ)⁻¹ • (α - α.compl₁₂ J.toLinearMap J.toLinearMap)
    exteriorIn e α ^ 2 * (((n - 2).factorial : ℝ)⁻¹ • (exteriorIn e ω) ^ (n - 2)) =
      (Λα ^ 2 - exteriorNormSq e α + 2 * exteriorNormSq e αminus) •
        ((n.factorial : ℝ)⁻¹ • (exteriorIn e ω) ^ n) := by
  dsimp only
  rw [exteriorIn_fundamental e J hJ hJJ, exteriorNormSq_anti e J hJ hJJ α hα]
  simp only [hJ]
  unfold exteriorIn exteriorNormSq
  exact coefficient_identity hn _ _ _ _ _ _ _

end HermitianTwoForm
end
