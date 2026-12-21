import NonlinearBKNMorphism.Geometry.KahlerFibrations.HermitianTwoFormWedgeIdentity
import NonlinearBKNMorphism.Analysis.Bochner.Pointwise

/-!
# Contraction and wedge products

A complex basis and its real and imaginary coordinate functions determine
a real unitary coframe. The following calculation establishes the degree
normalization in all positive dimensions, including dimension one.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner
open HermitianTwoForm
variable {n : ℕ}

private theorem sum_missing (hn : 0 < n) {R : Type*} [AddCommMonoid R]
    (f : Finset (Fin n) → R) :
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - 1), f s) =
      ∑ i, f (Finset.univ.erase i) := by
  symm
  refine Finset.sum_bij (fun i _ => Finset.univ.erase i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]⟩
  · intro i _ j _ eq
    by_contra hij
    have h : i ∈ Finset.univ.erase j := by simp [hij]
    rw [← eq] at h
    simp at h
  · intro s hs
    have h : (Finset.univ \ s).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        (Finset.mem_powersetCard.mp hs).2, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    refine ⟨i, Finset.mem_univ _, ?_⟩
    ext j
    have hm : j ∈ Finset.univ \ s ↔ j ∈ ({i} : Finset (Fin n)) := by rw [hi]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton] at hm
    simp [← hm]

section Coefficients
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
local notation "ιₑ" => ExteriorAlgebra.ι ℝ

private lemma swap (u v : W) : ιₑ u * ιₑ v = -(ιₑ v * ιₑ u) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap u v)

private lemma commute_pair (u v w : W) : Commute (ιₑ u) (ιₑ v * ιₑ w) := by
  change ιₑ u * (ιₑ v * ιₑ w) = ιₑ v * ιₑ w * ιₑ u
  rw [← mul_assoc, swap u v, neg_mul, mul_assoc, swap u w, mul_neg, neg_neg, mul_assoc]

variable (x y : Fin n → W)

private lemma pairwise_comm (i j : Fin n) : Commute (U x y i) (U x y j) :=
  (commute_pair _ _ _).mul_left (commute_pair _ _ _)

private lemma repeated_pair (i : Fin n) : U x y i * U x y i = 0 := by
  unfold U
  rw [mul_assoc, (commute_pair (y i) (x i) (y i)).eq, ← mul_assoc, ← mul_assoc,
    ExteriorAlgebra.ι_sq_zero, zero_mul, zero_mul]

private lemma split_prod {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) :
    P x y s = U x y i * P x y (s.erase i) :=
  (Finset.mul_noncommProd_erase s hi (U x y) (fun i _ j _ _ => pairwise_comm x y i j)
    (fun i _ j _ _ => pairwise_comm x y i j)).symm

private lemma repeated_covector {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) :
    ιₑ (x i) * P x y s = 0 ∧ ιₑ (y i) * P x y s = 0 := by
  rw [split_prod x y hi, U]
  constructor
  · rw [← mul_assoc, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, zero_mul]
  · rw [← mul_assoc, (commute_pair _ _ _).eq,
      mul_assoc (ιₑ (x i)) (ιₑ (y i)) (ιₑ (y i)), ExteriorAlgebra.ι_sq_zero,
      mul_zero, zero_mul]

private theorem keep_one (a : Fin n → ℝ) (A B C D : Fin n → Fin n → ℝ) (i : Fin n) :
    form x y a A B C D * P x y (Finset.univ.erase i) = a i • P x y Finset.univ := by
  let s := Finset.univ.erase i
  have hk {k : Fin n} (ne : k ≠ i) : k ∈ s := by simp [s, ne]
  change form x y a A B C D * P x y s = _
  unfold form
  rw [add_mul, Finset.sum_mul, Finset.sum_eq_single i]
  · have off_zero :
        (∑ k : Fin n, ∑ l ∈ Finset.univ.filter (k < ·), off x y A B C D k l) * P x y s = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun l hl => ?_
      have hkl := (Finset.mem_filter.mp hl).2
      unfold off
      by_cases hki : k = i
      · obtain ⟨hx,hy⟩ := repeated_covector x y (hk (hki ▸ hkl.ne' : l ≠ i))
        simp only [add_mul, smul_mul_assoc, mul_assoc, hx, hy, mul_zero, smul_zero, add_zero]
      · obtain ⟨hx,hy⟩ := repeated_covector x y (hk hki)
        have kill (v w : W) (hv : ιₑ v * P x y s = 0) : ιₑ v * ιₑ w * P x y s = 0 := by
          rw [swap, neg_mul, mul_assoc, hv, mul_zero, neg_zero]
        simp only [add_mul, smul_mul_assoc, kill _ _ hx, kill _ _ hy, smul_zero, add_zero]
    rw [off_zero, add_zero, split_prod x y (Finset.mem_univ i), smul_mul_assoc]
  · intro k _ hki
    rw [smul_mul_assoc, U, mul_assoc, (repeated_covector x y (hk hki)).2, mul_zero, smul_zero]
  · simp

/-- Off-diagonal entries disappear upon wedging with the penultimate power. -/
theorem wedge_trace (hn : 0 < n) (a : Fin n → ℝ) (A B C D : Fin n → Fin n → ℝ) :
    form x y a A B C D * (∑ i, U x y i) ^ (n - 1) =
      ((∑ i, a i) / (n : ℝ)) • (∑ i, U x y i) ^ n := by
  have top : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  have power (m : ℕ) : (∑ i, U x y i) ^ m =
      (m.factorial : ℝ) • ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m, P x y s :=
    pow_divided (U x y) (pairwise_comm x y) (repeated_pair x y) m
  have hfac : (n.factorial : ℝ) = n * ((n-1).factorial : ℝ) := by
    exact_mod_cast (show n.factorial = n * (n-1).factorial by
      cases n with
      | zero => omega
      | succ k => exact Nat.factorial_succ k)
  rw [power (n - 1), power n, top, Finset.sum_singleton, sum_missing hn, mul_smul_comm,
    Finset.mul_sum]
  simp only [keep_one, ← Finset.sum_smul, smul_smul, hfac]
  congr 1
  have nh : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end Coefficients
section Frame
variable {B : Type*} [AddCommGroup B] [Module ℂ B] [Module ℝ B] [IsScalarTower ℝ ℂ B]
    (e : Module.Basis (Fin n) ℂ B)

/-- The real coordinate and its partner take values 1 and 0 on `e i`. -/
def dx (i : Fin n) : B →ₗ[ℝ] ℝ := Complex.reLm.comp ((e.coord i).restrictScalars ℝ)
def dy (i : Fin n) : B →ₗ[ℝ] ℝ := Complex.imLm.comp ((e.coord i).restrictScalars ℝ)

theorem unitary_coordinates (i j : Fin n) :
    dx e i (e j) = (if j = i then 1 else 0) ∧
    dy e i (e j) = 0 ∧ dx e i (Complex.I • e j) = 0 ∧
    dy e i (Complex.I • e j) = (if j = i then 1 else 0) := by
  simp only [dx, dy, LinearMap.comp_apply, LinearMap.restrictScalars_apply, map_smul,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp_all

/-- The real fundamental two-form of the base in a unitary coframe. -/
def baseOmega : ExteriorAlgebra ℝ (B →ₗ[ℝ] ℝ) := ∑ i, U (dx e) (dy e) i

/-- Exterior representative in the coframe (dx₁,dy₁,…,dxₙ,dyₙ).
Only the alternating coefficients above the diagonal are needed. -/
def exterior (α : B → B → ℝ) : ExteriorAlgebra ℝ (B →ₗ[ℝ] ℝ) :=
  form (dx e) (dy e)
    (fun i => α (e i) (Complex.I • e i))
    (fun i j => α (e i) (e j))
    (fun i j => α (e i) (Complex.I • e j))
    (fun i j => α (Complex.I • e i) (e j))
    (fun i j => α (Complex.I • e i) (Complex.I • e j))

/-- The density in the definition of degree is the coefficient of
`α ∧ ω_S^(n-1)` with respect to the chosen volume `ω_S^n`. -/
theorem wedge_contraction (hn : 0 < n) (α : B → B → ℝ) :
    exterior e α * baseOmega e ^ (n - 1) =
      (contraction e α / n) • baseOmega e ^ n :=
  wedge_trace (dx e) (dy e) hn _ _ _ _ _

end Frame
end NonlinearBKNMorphism.Bochner
