import Mathlib

noncomputable section
open Polynomial
open scoped ComplexConjugate
namespace ComplexFiberBundle.Geometry.HarmonicMetrics.ExpTwist

variable {s : Finset ℂ} {p : ℂ → ℂ[X]}

private def term (x : ℂ) (q : ℂ[X]) (t : ℂ) := q.eval t * Complex.exp (x*t)

private def lower (a x : ℂ) (q : ℂ[X]) := derivative q + C (x-a) * q

private lemma deriv_term (a x : ℂ) (q : ℂ[X]) (t : ℂ) :
    HasDerivAt (term x q) (term x (lower a x q) t + a * term x q t) t := by
  have h := (q.hasDerivAt t).mul ((hasDerivAt_id' t).const_mul x).cexp
  simp only [term, lower, eval_add, eval_mul, eval_C]
  convert h using 1
  · rfl
  · ring

private lemma lower_ne (a x : ℂ) (h : x ≠ a) (q : ℂ[X]) (hq : q ≠ 0) :
    lower a x q ≠ 0 := by
  have hlt := degree_derivative_lt hq
  intro e
  have eq : derivative q = -(C (x-a) * q) := eq_neg_of_add_eq_zero_left e
  rw [eq,degree_neg,degree_C_mul (sub_ne_zero.mpr h)] at hlt
  exact lt_irrefl _ hlt

private lemma differentiate (a : ℂ) (h : ∀ t, ∑ x ∈ s, term x (p x) t = 0) :
    ∀ t, ∑ x ∈ s, term x (lower a x (p x)) t = 0 := by
  intro t
  have h₁ := HasDerivAt.fun_sum (u := s) (fun x _ => deriv_term a x (p x) t)
  have h₂ := h₁.unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall h))
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum,h t,mul_zero,add_zero] using h₂


private lemma independent (h : ∀ t, ∑ x ∈ s, term x (p x) t = 0) :
    ∀ x ∈ s, p x = 0 := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert a s ha ih =>
    have aux (k : ℕ) (q : ℂ → ℂ[X]) (hk : (q a).degree < k)
        (he : ∀ t, ∑ x ∈ insert a s, term x (q x) t = 0) : ∀ x ∈ s, q x = 0 := by
      induction k generalizing q with
      | zero =>
        have qa : q a = 0 := by
          by_contra hn
          rw [degree_eq_natDegree hn] at hk
          exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hk)
        apply ih
        intro t
        simpa only [Finset.sum_insert ha,qa,term,eval_zero,zero_mul,zero_add] using he t
      | succ k ind =>
        by_cases qa : q a = 0
        · exact ind q (by rw [qa,degree_zero]; exact WithBot.bot_lt_coe _) he
        have hd : (lower a a (q a)).degree < k := by
          simp only [lower,sub_self,map_zero,zero_mul,add_zero]
          exact lt_of_lt_of_le (degree_derivative_lt qa) (by
            rw [degree_eq_natDegree qa] at hk ⊢
            exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hk)))
        intro x hx
        by_contra hn
        exact lower_ne a x (by rintro rfl; contradiction) _ hn
          (ind _ hd (differentiate a he) x hx)
    have hp : ∀ x ∈ s, p x = 0 :=
      aux ((p a).natDegree + 1) p
        (lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_add_one _))) h
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · apply Polynomial.funext
      intro t
      have hz : ∑ b ∈ s, term b (p b) t = 0 :=
        Finset.sum_eq_zero (fun b hb => by simp [hp b hb,term])
      have hv := h t
      rw [Finset.sum_insert ha,hz,add_zero,term] at hv
      rw [eval_zero]
      exact (mul_eq_zero.mp hv).resolve_right (Complex.exp_ne_zero _)
    · exact hp x hx

/-- On an exponential polynomial, conjugate the frequencies and discard
the positive powers of the parameter. -/
def Twist (f g : ℂ → ℂ) : Prop :=
  ∃ (s : Finset ℂ) (p : ℂ → ℂ[X]),
    (∀ t, f t = ∑ x ∈ s, term x (p x) t) ∧
    ∀ t, g t = ∑ x ∈ s, term (conj x) (p x) 0 * Complex.exp (conj x*t)

variable {f g f' g' : ℂ → ℂ}

theorem Twist.zero (h : Twist f g) (hz : ∀ t, f t = 0) : ∀ t, g t = 0 := by
  obtain ⟨s,p,hf,hg⟩ := h
  have hp := independent (s := s) (p := p) fun t => (hf t).symm.trans (hz t)
  intro t
  rw [hg]
  exact Finset.sum_eq_zero (fun x hx => by simp [hp x hx,term])

theorem twist_term (a : ℂ) (q : ℂ[X]) :
    Twist (term a q) (fun t => q.eval 0 * Complex.exp (conj a*t)) := by
  refine ⟨{a},fun _ => q,fun t => ?_,fun t => ?_⟩ <;> simp [term]

theorem twist_const (c : ℂ) : Twist (fun _ => c) (fun _ => c) := by
  have h := twist_term 0 (C c)
  unfold term at h
  simpa using h

theorem twist_eval (q : ℂ[X]) :
    Twist (fun t => q.eval t) (fun _ => q.eval 0) := by
  have h := twist_term 0 q
  unfold term at h
  simpa using h

theorem twist_exp (a : ℂ) :
    Twist (fun t => Complex.exp (a*t)) (fun t => Complex.exp (conj a*t)) := by
  have h := twist_term a 1
  unfold term at h
  simpa using h

private lemma extend_sum {u : Finset ℂ} (hs : s ⊆ u) (F : ℂ → ℂ[X] → ℂ)
    (hF : ∀ x, F x 0 = 0) (p : ℂ → ℂ[X]) :
    ∑ x ∈ s, F x (p x) = ∑ x ∈ u, F x (if x ∈ s then p x else 0) := by
  classical
  calc
    _ = ∑ x ∈ s, F x (if x ∈ s then p x else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [ite_eq_left hx]
    _ = _ := Finset.sum_subset hs (fun x _ hx => by rw [ite_eq_right hx,hF])

theorem Twist.add (h : Twist f g) (h' : Twist f' g') :
    Twist (fun t => f t + f' t) (fun t => g t + g' t) := by
  classical
  obtain ⟨s,p,hf,hg⟩ := h
  obtain ⟨u,q,hf',hg'⟩ := h'
  refine ⟨s ∪ u,fun x => (if x ∈ s then p x else 0) + (if x ∈ u then q x else 0),?_,?_⟩
  · intro t
    let F := fun x z => term x z t
    have hF : ∀ x, F x 0 = 0 := by simp [F,term]
    dsimp only
    rw [hf,hf',extend_sum (u := s ∪ u) Finset.subset_union_left F hF p,
      extend_sum (u := s ∪ u) Finset.subset_union_right F hF q]
    simp only [F,term, eval_add,add_mul,Finset.sum_add_distrib]
  · intro t
    let F := fun x z => term (conj x) z 0 * Complex.exp (conj x*t)
    have hF : ∀ x, F x 0 = 0 := by simp [F,term]
    dsimp only
    rw [hg,hg',extend_sum (u := s ∪ u) Finset.subset_union_left F hF p,
      extend_sum (u := s ∪ u) Finset.subset_union_right F hF q]
    simp only [F,term, eval_add,add_mul,Finset.sum_add_distrib]

theorem twist_sum {ι : Type*} (u : Finset ι) {a b : ι → ℂ → ℂ}
    (h : ∀ i ∈ u, Twist (a i) (b i)) :
    Twist (fun t => ∑ i ∈ u, a i t) (fun t => ∑ i ∈ u, b i t) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using twist_const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

private theorem Twist.mul_term (h : Twist f g) (a : ℂ) (q : ℂ[X]) :
    Twist (fun t => f t * term a q t) (fun t => g t * (q.eval 0 * Complex.exp (conj a*t))) := by
  obtain ⟨s,p,hf,hg⟩ := h
  refine ⟨s.map (Equiv.addRight a).toEmbedding, fun x => p (x-a) * q,?_,?_⟩
  · intro t
    dsimp only
    rw [hf,Finset.sum_mul,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Equiv.toEmbedding_apply,Equiv.coe_addRight,add_sub_cancel_right,
      term,eval_mul,add_mul,Complex.exp_add]
    ring
  · intro t
    dsimp only
    rw [hg,Finset.sum_mul,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Equiv.toEmbedding_apply,Equiv.coe_addRight,add_sub_cancel_right,
      term,eval_mul,map_add,add_mul,Complex.exp_add,mul_zero,Complex.exp_zero,mul_one]
    ring

theorem Twist.mul (h : Twist f g) (h' : Twist f' g') :
    Twist (fun t => f t * f' t) (fun t => g t * g' t) := by
  obtain ⟨s,p,hf,hg⟩ := h'
  simp only [hf,hg,Finset.mul_sum]
  apply twist_sum
  intro x _
  simpa only [term,mul_zero,Complex.exp_zero,mul_one] using h.mul_term x (p x)

theorem twist_poly {ι : Type*} {a b : ℂ → ι → ℂ}
    (h : ∀ i, Twist (fun t => a t i) (fun t => b t i)) (P : MvPolynomial ι ℂ) :
    Twist (fun t => MvPolynomial.eval (a t) P) (fun t => MvPolynomial.eval (b t) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact twist_const c
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,MvPolynomial.eval_X]; exact hp.mul (h i)

end ComplexFiberBundle.Geometry.HarmonicMetrics.ExpTwist
end
