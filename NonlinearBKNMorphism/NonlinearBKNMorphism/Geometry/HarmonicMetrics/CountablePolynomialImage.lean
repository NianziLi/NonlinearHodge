import NonlinearBKNMorphism.Geometry.FlatBundles.MatrixSubgroupProjections
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Data.Finsupp.Encodable

noncomputable section
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates
open Module
namespace ComplexFiberBundle.Geometry.HarmonicMetrics

/-- Closed matrix subgroups contain every point of affine space satisfying
their polynomial equations, including the matrix inverse equations. -/
theorem matrix_coords_realized (R : ReductiveGroup) : Realized R.coord := by
  intro v hv
  obtain ⟨x,hx⟩ := (linearUnitCoordinates R.n).realized v
    (fun p hp => hv p (fun g _ => hp g.val (Set.mem_univ _)))
  have hm : x ∈ R.subgroup := by
    change x ∈ (R.subgroup : Set (LinearUnits R.n))
    rw [← R.closed]
    intro p hp
    rw [hx]
    exact hv p (fun g _ => hp g.val g.property)
  exact ⟨⟨x,hm⟩,hx⟩

variable {I X : Type} [Finite I] {a : X → I → ℂ}

/-- A regular function without zeros on a closed affine set has a
polynomial inverse there. -/
theorem inverse_on_realized (ha : Realized a) (P : MvPolynomial I ℂ)
    (hn : ∀ x, MvPolynomial.eval (a x) P ≠ 0) :
    ∃ Q : MvPolynomial I ℂ, ∀ x, MvPolynomial.eval (a x) P * MvPolynomial.eval (a x) Q = 1 := by
  let J := MvPolynomial.vanishingIdeal ℂ (Set.range a)
  let K := Ideal.span ({P} : Set (MvPolynomial I ℂ))
  have h : J ⊔ K = ⊤ := by
    by_contra h
    obtain ⟨M,hmax,hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨v,hv⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hmax
    have sol : Solves a Set.univ v := by
      intro p hp
      have hj : p ∈ J := by
        rintro _ ⟨x,rfl⟩
        exact hp x (Set.mem_univ _)
      have hm : p ∈ M := hle (Submodule.mem_sup_left hj)
      rw [hv, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hm
      exact hm
    obtain ⟨x,hx⟩ := ha v sol
    have hk : P ∈ K := Ideal.subset_span (Set.mem_singleton _)
    have hm : P ∈ M := hle (Submodule.mem_sup_right hk)
    rw [hv, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hm
    apply hn x
    rw [hx]
    exact hm
  have hone : (1 : MvPolynomial I ℂ) ∈ J ⊔ K := by rw [h]; exact Submodule.mem_top
  obtain ⟨p,hp,q,hq,hpq⟩ := Submodule.mem_sup.mp hone
  obtain ⟨Q,rfl⟩ := Ideal.mem_span_singleton.mp hq
  refine ⟨Q, fun x => ?_⟩
  have hp' : MvPolynomial.eval (a x) p = 0 := hp _ ⟨x,rfl⟩
  have he := congrArg (MvPolynomial.eval (a x)) hpq
  rw [map_add, hp', zero_add, map_mul, map_one] at he
  exact he

omit [Finite I] in
/-- If the image of a function is infinite, its reciprocals at different
omitted values are linearly independent, as are any polynomial lifts. -/
theorem independent_inverse_polynomials {f : X → ℂ} (hf : (Set.range f).Infinite)
    (Q : ↥((Set.range f)ᶜ) → MvPolynomial I ℂ)
    (hQ : ∀ i x, (f x - i.val) * MvPolynomial.eval (a x) (Q i) = 1) :
    LinearIndependent ℂ Q := by
  classical
  refine linearIndependent_iff'.2 fun s m hm i hi => ?_
  let p : Polynomial ℂ := ∑ j ∈ s, Polynomial.C (m j) *
    ∏ k ∈ s.erase j, (Polynomial.X - Polynomial.C k.val)
  have hp (x : X) : p.eval (f x) = 0 := by
    let b := ∏ k ∈ s, (f x - k.val)
    have hprod (j) (hj : j ∈ s) : b * MvPolynomial.eval (a x) (Q j) =
        ∏ k ∈ s.erase j, (f x - k.val) := by
      unfold b
      rw [← s.prod_erase_mul _ hj, mul_assoc, hQ, mul_one]
    have he := congrArg (MvPolynomial.eval (a x)) hm
    simp only [MvPolynomial.smul_eq_C_mul, map_sum, map_mul, MvPolynomial.eval_C, map_zero] at he
    change Polynomial.evalRingHom (f x) p = 0
    simp only [p, map_sum, map_mul, map_prod, map_sub]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C]
    rw [← mul_zero b, ← he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mul_left_comm, hprod j hj]
  have hz : p = 0 := Polynomial.eq_of_infinite_eval_eq p 0 (hf.mono (by
    rintro _ ⟨x,rfl⟩
    exact (hp x).trans Polynomial.eval_zero.symm))
  have hval := congrArg (Polynomial.evalRingHom i.val) hz
  simp only [p, map_sum, map_mul, map_prod, map_sub, map_zero] at hval
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C] at hval
  rw [Finset.sum_eq_single_of_mem i hi] at hval
  · refine (mul_eq_zero.mp hval).resolve_right (Finset.prod_ne_zero_iff.mpr ?_)
    intro j hj
    exact sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj) (Subtype.ext h.symm))
  · intro j _ hji
    have hmem := Finset.mem_erase.mpr ⟨Ne.symm hji,hi⟩
    rw [← (s.erase j).prod_erase_mul _ hmem, sub_self, mul_zero, mul_zero]

/-- An infinite polynomial image of a closed affine set omits at most
countably many complex numbers. -/
theorem countable_compl_of_infinite (ha : Realized a) (P : MvPolynomial I ℂ)
    (hi : (Set.range (fun x => MvPolynomial.eval (a x) P)).Infinite) :
    ((Set.range (fun x => MvPolynomial.eval (a x) P))ᶜ).Countable := by
  let f : X → ℂ := fun x => MvPolynomial.eval (a x) P
  have h (i : ↥((Set.range f)ᶜ)) :
      ∃ Q : MvPolynomial I ℂ, ∀ x, (f x - i.val) * MvPolynomial.eval (a x) Q = 1 := by
    have hn (x : X) : MvPolynomial.eval (a x) (P - MvPolynomial.C i.val) ≠ 0 := by
      rw [map_sub, MvPolynomial.eval_C]
      exact sub_ne_zero.mpr (fun he => i.property ⟨x,he⟩)
    obtain ⟨Q,hQ⟩ := inverse_on_realized ha _ hn
    exact ⟨Q, fun x => by simpa only [map_sub, MvPolynomial.eval_C, f] using hQ x⟩
  choose Q hQ using h
  have hind := independent_inverse_polynomials (a := a) hi Q hQ
  apply Cardinal.le_aleph0_iff_set_countable.mp
  apply hind.cardinal_le_rank.trans
  rw [← (MvPolynomial.basisMonomials I ℂ).mk_eq_rank'']
  exact Cardinal.mk_le_aleph0

theorem finite_range_of_countable (R : ReductiveGroup) (P : MvPolynomial (Slot R.n) ℂ)
    (h : (Set.range (fun g : R.Points => MvPolynomial.eval (R.coord g) P)).Countable) :
    (Set.range (fun g : R.Points => MvPolynomial.eval (R.coord g) P)).Finite := by
  by_contra hi
  have hc := h.union (countable_compl_of_infinite (matrix_coords_realized R) P hi)
  rw [Set.union_compl_self] at hc
  exact not_countable_complex hc

end ComplexFiberBundle.Geometry.HarmonicMetrics
