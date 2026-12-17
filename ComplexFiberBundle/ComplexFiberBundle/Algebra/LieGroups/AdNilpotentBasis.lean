import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Killing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.Abel

/-!
Li–Sheng, Nonlinear Riemann–Hilbert correspondence, proof of Lemma 3.23,
near line 1455. This is the Lie algebra step for the semisimple factor.

Write N for the span of the ad-nilpotent elements. We use the auxiliary
ideal I spanned by the images of the d-th powers of adjoint operators,
where d is the dimension. Generalized weights show that I lies in N.
Taking the linear coefficient of a polynomial implements the infinitesimal
invariance argument. Cartan's criterion then gives a complementary Killing
orthogonal ideal, whose elements have adjoint power d + 1 equal to zero.
-/

namespace ComplexFiberBundle.Algebra.LieGroups

noncomputable section

open LieAlgebra

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private def shifted (A : Module.End ℂ V) (a : ℂ) : Module.End ℂ V :=
  A - a • (1 : Module.End ℂ V)

private lemma shifted_apply (A : Module.End ℂ V) (a : ℂ) (v : V) :
    shifted A a v = A v - a • v := rfl

/-- Some natural multiple of a nonzero scalar lies outside the spectrum. -/
private lemma regular_multiple [FiniteDimensional ℂ V] (A : Module.End ℂ V)
    {a : ℂ} (ha : a ≠ 0) :
    ∃ n : ℕ, ∀ k : ℕ, ∀ v : V,
      (shifted A ((n : ℂ) * a) ^ k) v = 0 → v = 0 := by
  classical
  have hfin : Set.Finite {b : ℂ | A.HasEigenvalue b} := by
    first
    | exact A.finite_hasEigenvalue
    | exact (inferInstance : Finite A.Eigenvalues)
    | exact Set.toFinite _
  have hinj : Function.Injective (fun n : ℕ => (n : ℂ) * a) := by
    intro i j h
    exact Nat.cast_injective (mul_right_cancel₀ ha h)
  have hex : ∃ n : ℕ, ¬ A.HasEigenvalue ((n : ℂ) * a) := by
    by_contra h
    refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
    rintro _ ⟨n, rfl⟩
    by_contra hn
    exact h ⟨n, hn⟩
  obtain ⟨n, hn⟩ := hex
  have hbot : A.eigenspace ((n : ℂ) * a) = ⊥ := by
    by_contra hne
    apply hn
    first
    | exact hne
    | exact Module.End.hasEigenvalue_iff.mpr hne
  refine ⟨n, ?_⟩
  intro k v hv
  induction k generalizing v with
  | zero => simpa only [pow_zero, Module.End.one_apply] using hv
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply] at hv
    have he := ih _ hv
    rw [shifted_apply, sub_eq_zero] at he
    have hm : v ∈ A.eigenspace ((n : ℂ) * a) :=
      Module.End.mem_eigenspace_iff.mpr he
    rw [hbot] at hm
    exact hm

/-- Generalized weights add under multiplication for a derivation. -/
private lemma generalized_product (D : Module.End ℂ (Module.End ℂ V))
    (hD : ∀ P Q : Module.End ℂ V, D (P * Q) = D P * Q + P * D Q)
    (a b : ℂ) (m n : ℕ) (P Q : Module.End ℂ V)
    (hP : (shifted D a ^ m) P = 0) (hQ : (shifted D b ^ n) Q = 0) :
    (shifted D (a + b) ^ (m + n)) (P * Q) = 0 := by
  induction m generalizing n P Q with
  | zero =>
    simp only [pow_zero, Module.End.one_apply] at hP
    rw [hP, zero_mul, map_zero]
  | succ m hm =>
    induction n generalizing Q with
    | zero =>
      simp only [pow_zero, Module.End.one_apply] at hQ
      rw [hQ, mul_zero, map_zero]
    | succ n hn =>
      have hP' : (shifted D a ^ m) (shifted D a P) = 0 := by
        rw [pow_succ, Module.End.mul_apply] at hP
        exact hP
      have hQ' : (shifted D b ^ n) (shifted D b Q) = 0 := by
        rw [pow_succ, Module.End.mul_apply] at hQ
        exact hQ
      have hstep : shifted D (a + b) (P * Q) =
          shifted D a P * Q + P * shifted D b Q := by
        simp only [shifted_apply, hD, add_smul, sub_mul, mul_sub,
          smul_mul_assoc, mul_smul_comm]
        abel
      change (shifted D (a + b) ^ ((m.succ + n) + 1)) (P * Q) = 0
      rw [pow_succ, Module.End.mul_apply, hstep, map_add,
        hn _ hQ', add_zero, Nat.succ_add]
      exact hm n.succ _ _ hP' hQ

end Linear

section Adjoint

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- A vector of nonzero generalized adjoint weight is ad-nilpotent.
The successive powers of its adjoint have weights n times the given
weight for the commutator action on the endomorphism algebra. -/
private lemma nilpotent_of_weight [FiniteDimensional ℂ L] (x v : L)
    {a : ℂ} (ha : a ≠ 0) (k : ℕ)
    (hv : (shifted (ad ℂ L x) a ^ k) v = 0) :
    IsNilpotent (ad ℂ L v) := by
  let A := ad ℂ L x
  let D : Module.End ℂ (Module.End ℂ L) :=
    { toFun := fun T => A * T - T * A
      map_add' := by
        intro S T
        change A * (S + T) - (S + T) * A = (A * S - S * A) + (A * T - T * A)
        rw [mul_add, add_mul, add_sub_add_comm]
      map_smul' := by
        intro c T
        change A * (c • T) - (c • T) * A = c • (A * T - T * A)
        rw [mul_smul_comm, smul_mul_assoc, smul_sub] }
  let P := ad ℂ L v
  have hD (S T : Module.End ℂ L) : D (S * T) = D S * T + S * D T := by
    change A * (S * T) - (S * T) * A =
      (A * S - S * A) * T + S * (A * T - T * A)
    simp only [sub_mul, mul_sub, mul_assoc]
    abel
  have had (z : L) : shifted D a (ad ℂ L z) = ad ℂ L (shifted A a z) := by
    apply LinearMap.ext
    intro w
    change ⁅x, ⁅z, w⁆⁆ - ⁅z, ⁅x, w⁆⁆ - a • ⁅z, w⁆ =
      ⁅⁅x, z⁆ - a • z, w⁆
    rw [leibniz_lie x z w, add_sub_cancel_right, sub_lie, smul_lie]
  have hpow (r : ℕ) :
      (shifted D a ^ r) P = ad ℂ L ((shifted A a ^ r) v) := by
    induction r with
    | zero => simp only [pow_zero, Module.End.one_apply, P]
    | succ r ih => simp only [pow_succ', Module.End.mul_apply, ih, had]
  have hP : (shifted D a ^ k) P = 0 := by
    rw [hpow]
    change (shifted A a ^ k) v = 0 at hv
    rw [hv, map_zero]
  have hweights (n : ℕ) :
      ∃ r : ℕ, (shifted D ((n : ℂ) * a) ^ r) (P ^ n) = 0 := by
    induction n with
    | zero =>
      refine ⟨1, ?_⟩
      rw [Nat.cast_zero, zero_mul, pow_one, pow_zero, shifted_apply,
        zero_smul, sub_zero]
      change A * 1 - 1 * A = 0
      rw [mul_one, one_mul, sub_self]
    | succ n ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨r + k, ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
      exact generalized_product D hD _ _ r k _ _ hr hP
  obtain ⟨n, hn⟩ := regular_multiple D ha
  obtain ⟨r, hr⟩ := hweights n
  exact ⟨n, hn r _ hr⟩

/-- The top-dimensional power kills the generalized zero eigenspace.
Every other generalized eigenspace consists of ad-nilpotent vectors. -/
private lemma power_mem_span [FiniteDimensional ℂ L] (x y : L) :
    (ad ℂ L x ^ Module.finrank ℂ L) y ∈
      Submodule.span ℂ {v : L | IsNilpotent (ad ℂ L v)} := by
  classical
  let d := Module.finrank ℂ L
  let A := ad ℂ L x
  let N := Submodule.span ℂ {v : L | IsNilpotent (ad ℂ L v)}
  have hsum : (⨆ a : ℂ, A.genEigenspace a d) = ⊤ := by
    first
    | apply Module.End.iSup_genEigenspace_eq_top <;> exact le_rfl
    | simpa only [d, Module.End.genEigenspace_finrank_eq_maxGenEigenspace] using
        Module.End.iSup_maxGenEigenspace_eq_top A
    | simpa only [d, Module.End.maxGenEigenspace_eq_genEigenspace_finrank] using
        Module.End.iSup_maxGenEigenspace_eq_top A
  suffices h : (⊤ : Submodule ℂ L) ≤ N.comap (A ^ d) by
    exact h (show y ∈ (⊤ : Submodule ℂ L) by trivial)
  rw [← hsum]
  apply iSup_le
  intro a v hv
  change (A ^ d) v ∈ N
  have hw : (shifted A a ^ d) v = 0 := by
    simp only [Module.End.genEigenspace_nat, LinearMap.mem_ker] at hv
    exact hv
  by_cases ha : a = 0
  · subst a
    simp only [shifted, zero_smul, sub_zero] at hw
    rw [hw]
    exact N.zero_mem
  have hc : Commute (shifted A a) A := by
    change shifted A a * A = A * shifted A a
    apply LinearMap.ext
    intro w
    change A (A w) - a • A w = A (A w - a • w)
    rw [map_sub, map_smul]
  have he := congrArg (fun T : Module.End ℂ L => T v)
    ((hc.pow_left d).pow_right d).eq
  change (shifted A a ^ d) ((A ^ d) v) = (A ^ d) ((shifted A a ^ d) v) at he
  rw [hw, map_zero] at he
  apply Submodule.subset_span
  change IsNilpotent (ad ℂ L ((A ^ d) v))
  exact nilpotent_of_weight x _ ha d he

/-- The coefficient of t in the variation of an adjoint power is its
commutator with ad z. This is the algebraic infinitesimal inner action. -/
private lemma adjoint_variation (n : ℕ) (x y z : L) (f : Module.Dual ℂ L) :
    ∃ p : Polynomial ℂ, (∀ t : ℂ,
      p.eval t = f ((ad ℂ L (x + t • ⁅z, x⁆) ^ n) y)) ∧
      p.coeff 1 = f (⁅z, (ad ℂ L x ^ n) y⁆ - (ad ℂ L x ^ n) ⁅z, y⁆) := by
  induction n generalizing f with
  | zero =>
    refine ⟨Polynomial.C (f y), ?_, ?_⟩
    · intro t
      simp
    · simp [Polynomial.coeff_C]
  | succ n ih =>
    obtain ⟨p, hp, hp1⟩ := ih (f.comp (ad ℂ L x))
    obtain ⟨q, hq, _⟩ := ih (f.comp (ad ℂ L ⁅z, x⁆))
    refine ⟨p + Polynomial.X * q, ?_, ?_⟩
    · intro t
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        hp, hq, pow_succ', Module.End.mul_apply]
      let w := (ad ℂ L (x + t • ⁅z, x⁆) ^ n) y
      change f ⁅x, w⁆ + t * f ⁅⁅z, x⁆, w⁆ = f ⁅x + t • ⁅z, x⁆, w⁆
      rw [add_lie, smul_lie, map_add, map_smul, smul_eq_mul]
    · change (p + Polynomial.X * q).coeff (0 + 1) = _
      rw [Polynomial.coeff_add, Polynomial.coeff_X_mul, hp1,
        Polynomial.coeff_zero_eq_eval_zero, hq, zero_smul, add_zero, pow_succ']
      let u := (ad ℂ L x ^ n) y
      let v := (ad ℂ L x ^ n) ⁅z, y⁆
      change f ⁅x, ⁅z, u⁆ - v⁆ + f ⁅⁅z, x⁆, u⁆ =
        f (⁅z, ⁅x, u⁆⁆ - ⁅x, v⁆)
      rw [← map_add, lie_sub, leibniz_lie z x u, add_comm, add_sub_assoc]

variable [FiniteDimensional ℂ L]

private lemma mem_of_annihilator (U : Submodule ℂ L) (w : L)
    (h : ∀ f : Module.Dual ℂ L, (∀ v ∈ U, f v = 0) → f w = 0) :
    w ∈ U := by
  have hm (v : L) : U.mkQ v = 0 ↔ v ∈ U := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  apply (hm w).mp
  let b := Module.finBasis ℂ (L ⧸ U)
  apply b.repr.injective
  rw [map_zero]
  apply Finsupp.ext
  intro i
  exact h ((b.coord i).comp U.mkQ) (by
    intro v hv
    rw [LinearMap.comp_apply, (hm v).mpr hv, map_zero])

private lemma span_ad_nilpotent (hr : radical ℂ L = ⊥) :
    Submodule.span ℂ {v : L | IsNilpotent (ad ℂ L v)} = ⊤ := by
  classical
  letI : HasTrivialRadical ℂ L := ⟨hr⟩
  letI : IsKilling ℂ L := by
    first
    | infer_instance
    | exact (LieAlgebra.hasTrivialRadical_iff_isKilling ℂ L).mp inferInstance
    | apply LieAlgebra.HasTrivialRadical.isKilling <;> infer_instance
    | apply LieAlgebra.isKilling_of_hasTrivialRadical <;> infer_instance
  let d := Module.finrank ℂ L
  let g : L × L → L := fun p => (ad ℂ L p.1 ^ d) p.2
  let U := Submodule.span ℂ (Set.range g)
  let N := Submodule.span ℂ {v : L | IsNilpotent (ad ℂ L v)}
  have hg (x y : L) : (ad ℂ L x ^ d) y ∈ U := by
    change g (x, y) ∈ Submodule.span ℂ (Set.range g)
    exact Submodule.subset_span ⟨(x, y), rfl⟩
  have hstable (z : L) : U ≤ U.comap (ad ℂ L z) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change ⁅z, (ad ℂ L x ^ d) y⁆ ∈ U
    apply mem_of_annihilator
    intro f hf
    obtain ⟨p, hp, hp1⟩ := adjoint_variation d x y z f
    have ep : p = 0 := by
      apply Polynomial.funext
      intro t
      rw [hp, hf _ (hg (x + t • ⁅z, x⁆) y), Polynomial.eval_zero]
    rw [ep, Polynomial.coeff_zero, map_sub, hf _ (hg x ⁅z, y⁆), sub_zero] at hp1
    exact hp1.symm
  let I : LieIdeal ℂ L := ⟨U, by
    intro z y hy
    exact hstable z hy⟩
  let J := LieIdeal.killingCompl ℂ L I
  have hc : IsCompl I J := by
    apply LieIdeal.isCompl_killingCompl
  have hcomm (x : L) (hx : x ∈ J) (y : L) (hy : y ∈ I) : ⁅x, y⁆ = 0 := by
    have hm : ⁅x, y⁆ ∈ I ⊓ J := by
      refine ⟨I.lie_mem hy, ?_⟩
      rw [← lie_skew x y]
      exact J.toSubmodule.neg_mem (J.lie_mem hx)
    rw [hc.inf_eq_bot] at hm
    exact hm
  have hI : I.toSubmodule ≤ N := by
    change U ≤ N
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact power_mem_span x y
  have hJ : J.toSubmodule ≤ N := by
    intro x hx
    apply Submodule.subset_span
    change IsNilpotent (ad ℂ L x)
    refine ⟨d + 1, ?_⟩
    rw [pow_succ']
    apply LinearMap.ext
    intro y
    exact hcomm x hx ((ad ℂ L x ^ d) y) (hg x y)
  have htop : I.toSubmodule ⊔ J.toSubmodule = (⊤ : Submodule ℂ L) := by
    simpa using congrArg (fun K : LieIdeal ℂ L => K.toSubmodule) hc.sup_eq_top
  apply top_unique
  rw [← htop]
  exact sup_le hI hJ

end Adjoint

/-- A finite-dimensional complex Lie algebra with zero solvable radical
has a complex basis consisting of elements with nilpotent adjoint action. -/
theorem exists_ad_nilpotent_basis (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (hr : LieAlgebra.radical ℂ L = ⊥) :
    ∃ X : Module.Basis (Fin (Module.finrank ℂ L)) ℂ L,
      ∀ i, IsNilpotent (LieAlgebra.ad ℂ L (X i)) := by
  classical
  let s := {x : L | IsNilpotent (ad ℂ L x)}
  have hs : Submodule.span ℂ s = ⊤ := span_ad_nilpotent hr
  obtain ⟨t, ht, hspan, hlin⟩ := exists_linearIndependent ℂ s
  let v : t → L := fun i => i.1
  have hl : LinearIndependent ℂ v := hlin
  have hv : Set.range v = t := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨i, rfl⟩
      exact i.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have ht' : (⊤ : Submodule ℂ L) ≤ Submodule.span ℂ (Set.range v) := by
    rw [hv, ← hs]
    exact le_of_eq hspan.symm
  let b : Module.Basis t ℂ L := Module.Basis.mk hl ht'
  have hb (i : t) : b i = i.val := by simp [b, v]
  letI : Finite t := by
    first
    | exact Module.Finite.finite_basis b
    | exact hl.finite
  letI : Fintype t := Fintype.ofFinite t
  let e : t ≃ Fin (Module.finrank ℂ L) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  refine ⟨b.reindex e, ?_⟩
  intro i
  rw [Module.Basis.reindex_apply, hb]
  exact ht (e.symm i).property

end

end ComplexFiberBundle.Algebra.LieGroups
