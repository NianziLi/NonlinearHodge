import ComplexFiberBundle.Geometry.Mabuchi.NormalizedMabuchiPullback
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators

noncomputable section
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open Equiv
namespace ComplexFiberBundle.Geometry.Mabuchi

set_option maxHeartbeats 2400000

namespace NormalizedVolume

variable {n : ℕ}

/-- Reordering the pairs of axes and choosing an order in each pair. -/
def arrange (f : Perm (Fin n) × (Fin n → Perm Bool)) : Perm (Fin n × Bool) :=
  (prodCongrRight f.2).trans (prodCongrLeft (fun _ : Bool => f.1))

theorem arrange_apply (f : Perm (Fin n) × (Fin n → Perm Bool)) (i : Fin n) (b : Bool) :
    arrange f (i,b) = (f.1 i, f.2 i b) := rfl

theorem arrange_injective : Function.Injective (arrange (n := n)) := by
  intro f g h
  apply Prod.ext
  · apply Equiv.ext
    intro i
    exact congrArg Prod.fst (DFunLike.congr_fun h (i,false))
  · funext i
    apply Equiv.ext
    intro b
    exact congrArg Prod.snd (DFunLike.congr_fun h (i,b))

theorem arrange_range (σ : Perm (Fin n × Bool))
    (h : ∀ i, (σ (i,false)).1 = (σ (i,true)).1) :
    σ ∈ Set.range arrange := by
  let π : Fin n → Fin n := fun i => (σ (i,false)).1
  have he (i : Fin n) (b : Bool) : π i = (σ (i,b)).1 := by
    cases b
    · rfl
    · exact h i
  have hp : Function.Surjective π := by
    intro j
    obtain ⟨⟨i,b⟩, hi⟩ := σ.surjective (j,false)
    exact ⟨i, (he i b).trans (congrArg Prod.fst hi)⟩
  have hf (i : Fin n) : Function.Injective (fun b => (σ (i,b)).2) := by
    intro a b hab
    exact congrArg Prod.snd (σ.injective (Prod.ext ((he i a).symm.trans (he i b)) hab))
  refine ⟨⟨Equiv.ofBijective π (Finite.surjective_iff_bijective.mp hp),
    fun i => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hf i))⟩, ?_⟩
  apply Equiv.ext
  rintro ⟨i,b⟩
  exact Prod.ext (he i b) rfl

theorem arrange_sign (f : Perm (Fin n) × (Fin n → Perm Bool)) :
    Perm.sign (arrange f) = ∏ i, Perm.sign (f.2 i) := by
  rw [arrange, Perm.sign_trans, Perm.sign_prodCongrLeft, Perm.sign_prodCongrRight,
    Fintype.prod_bool, Int.units_mul_self, one_mul]


theorem bool_sign (σ : Perm Bool) :
    ((Perm.sign σ : ℤ) : ℝ) = if σ false then -1 else 1 := by
  have hn : σ false ≠ σ true := σ.injective.ne (by decide)
  cases h : σ false with
  | false =>
    have ht : σ true = true := by
      cases t : σ true
      · exact (hn (h.trans t.symm)).elim
      · rfl
    have he : σ = 1 := by
      apply Equiv.ext
      rintro (_|_)
      · exact h
      · exact ht
    simp [he]
  | true =>
    have ht : σ true = false := by
      cases t : σ true
      · rfl
      · exact (hn (h.trans t.symm)).elim
    have he : σ = Equiv.swap false true := by
      apply Equiv.ext
      rintro (_|_)
      · simpa using h
      · simpa using ht
    simp [he, Perm.sign_swap (show false ≠ true by decide)]

end NormalizedVolume

open NormalizedVolume

/-- On a unitary frame the normalized Kähler volume has coefficient one.
Each nonzero summand orders the complex coordinate pairs and chooses
one of two orders within each pair. Its two signs cancel. -/
theorem normalized_coefficient {n : ℕ} (A : Bilinear n)
    (ha : ∀ i j : Fin n × Bool, A (axis i) (axis j) =
      if i.1 = j.1 ∧ i.2 ≠ j.2 then (if i.2 then (-1:ℝ) else 1) else 0) :
    volumeCoefficient A = 1 := by
  let term (σ : Perm (Fin n × Bool)) := ((Perm.sign σ : ℤ) : ℝ) *
    ∏ i : Fin n, A (axis (σ (i,false))) (axis (σ (i,true)))
  have hz (σ : Perm (Fin n × Bool)) (h : σ ∉ Set.range arrange) : term σ = 0 := by
    have hn : ¬∀ i, (σ (i,false)).1 = (σ (i,true)).1 := fun e => h (arrange_range σ e)
    obtain ⟨i,hi⟩ := not_forall.mp hn
    unfold term
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [ha, ite_eq_right (fun e => hi e.1)]
  have hu (f : Perm (Fin n) × (Fin n → Perm Bool)) : 1 = term (arrange f) := by
    have h (i : Fin n) :
        A (axis (arrange f (i,false))) (axis (arrange f (i,true))) =
          ((Perm.sign (f.2 i) : ℤ) : ℝ) := by
      rw [ha, arrange_apply, arrange_apply, bool_sign]
      exact ite_eq_left ⟨rfl, (f.2 i).injective.ne (show false ≠ true by decide)⟩
    unfold term
    simp_rw [h]
    rw [arrange_sign, ← Int.cast_prod, ← Units.coe_prod, ← Int.cast_mul, Int.units_coe_mul_self,
      Int.cast_one]
  have hs := Fintype.sum_of_injective _ arrange_injective (fun _ => (1:ℝ)) term hz hu
  change (∑ σ, term σ) / ((2:ℝ)^n * (n.factorial : ℝ)) = 1
  rw [← hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_bool, Nat.factorial_two, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_comm]
  exact div_self (mul_ne_zero (pow_ne_zero n two_ne_zero)
    (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'))

end ComplexFiberBundle.Geometry.Mabuchi
end
