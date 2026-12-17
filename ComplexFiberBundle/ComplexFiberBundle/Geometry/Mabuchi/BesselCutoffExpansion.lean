import ComplexFiberBundle.Geometry.Mabuchi.BesselLocalData
import ComplexFiberBundle.Geometry.Mabuchi.BesselJet
import ComplexFiberBundle.Geometry.Mabuchi.BesselSecondData

/-! Finite sums of derivatives with coefficients supported inside an open set. -/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Analysis.Elliptic.Bessel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem TestOn.coefficient {U : Set E} (hU : IsOpen U) {a c : E → ℝ} (ha : TestOn U a)
    (hc : ContDiffOn ℝ ∞ c U) : TestOn U (fun x => c x * a x) := by
  have hs : tsupport (fun x => c x * a x) ⊆ tsupport a := by
    apply closure_mono
    intro x hx
    exact fun h => hx (by simp [h])
  refine ⟨⟨contDiff_iff_contDiffAt.mpr ?_,ha.1.2.of_isClosed_subset (isClosed_tsupport _) hs⟩,
    hs.trans ha.2⟩
  intro x
  by_cases hx : x ∈ U
  · exact (hc.contDiffAt (hU.mem_nhds hx)).mul ha.1.1.contDiffAt
  · have hn : x ∉ tsupport a := fun h => hx (ha.2 h)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds hn] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

variable (b : Module.Basis ι ℝ E)

theorem TestOn.coordinate {U : Set E} {a : E → ℝ} (ha : TestOn U a) (i : ι) :
    TestOn U (jet b [i] a) :=
  ⟨ha.1.jet b [i],(tsupport_fderiv_apply_subset ℝ (b i)).trans ha.2⟩

namespace Cutoff

/-- An expression of order strictly less than n, with a fixed finite list of
coefficients and words for all tests. -/
def Below (U : Set E) (n : ℕ) (A : (E → ℝ) → E → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a : J → E → ℝ) (v : J → List ι),
    (∀ j, TestOn U (a j)) ∧ (∀ j, (v j).length < n) ∧
      ∀ f, Test f → ∀ x ∈ U, A f x = ∑ j, a j x * jet b (v j) f x

variable {b} {U : Set E} {n : ℕ} {A B : (E → ℝ) → E → ℝ}

theorem Below.congr (h : Below b U n A)
    (e : ∀ f, Test f → ∀ x ∈ U, A f x = B f x) : Below b U n B := by
  obtain ⟨J,F,a,v,ha,hv,he⟩ := h
  exact ⟨J,F,a,v,ha,hv,fun f hf x hx => (e f hf x hx).symm.trans (he f hf x hx)⟩

theorem Below.zero : Below b U n (fun _ _ => 0) :=
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun j => j.elim,fun j => j.elim,by simp⟩

theorem Below.term {a : E → ℝ} (ha : TestOn U a) (v : List ι) (hv : v.length < n) :
    Below b U n (fun f x => a x * jet b v f x) :=
  ⟨Unit,inferInstance,fun _ => a,fun _ => v,fun _ => ha,fun _ => hv,by simp⟩

theorem Below.add (h : Below b U n A) (k : Below b U n B) :
    Below b U n (fun f x => A f x + B f x) := by
  obtain ⟨J,F,a,v,ha,hv,he⟩ := h
  obtain ⟨K,G,c,w,hc,hw,hf⟩ := k
  refine ⟨J ⊕ K,inferInstance,Sum.elim a c,Sum.elim v w,?_,?_,?_⟩
  · rintro (i|j)
    · exact ha i
    · exact hc j
  · rintro (i|j)
    · exact hv i
    · exact hw j
  intro f h x hx
  simp [Fintype.sum_sum_type,he f h x hx,hf f h x hx]

theorem Below.sum {I : Type} [Fintype I] {A : I → (E → ℝ) → E → ℝ}
    (h : ∀ i, Below b U n (A i)) : Below b U n (fun f x => ∑ i, A i f x) := by
  unfold Below at h
  choose J F a v ha hv e using h
  let _ : ∀ i, Fintype (J i) := F
  refine ⟨Σ i, J i,inferInstance,fun p => a p.1 p.2,fun p => v p.1 p.2,
    fun p => ha p.1 p.2,fun p => hv p.1 p.2,?_⟩
  intro f hf x hx
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => e i f hf x hx

theorem Below.coefficient (h : Below b U n A) (hU : IsOpen U)
    {c : E → ℝ} (hc : ContDiffOn ℝ ∞ c U) :
    Below b U n (fun f x => c x * A f x) := by
  obtain ⟨J,F,a,v,ha,hv,he⟩ := h
  refine ⟨J,F,fun i x => c x * a i x,v,fun i => (ha i).coefficient hU hc,hv,?_⟩
  intro f hf x hx
  change c x * A f x = _
  rw [he f hf x hx,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem Below.sub (h : Below b U n A) (hU : IsOpen U) (k : Below b U n B) :
    Below b U n (fun f x => A f x - B f x) := by
  refine (h.add (k.coefficient hU (contDiffOn_const (c := (-1:ℝ))))).congr ?_
  intro f hf x hx
  simp [sub_eq_add_neg]

theorem Below.mono (h : Below b U n A) {m : ℕ} (hn : n ≤ m) : Below b U m A := by
  obtain ⟨J,F,a,v,ha,hv,he⟩ := h
  exact ⟨J,F,a,v,ha,fun j => (hv j).trans_le hn,he⟩

theorem Below.enumerate (h : Below b U n A) :
    ∃ (m : ℕ) (a : Fin m → E → ℝ) (v : Fin m → List ι),
    (∀ j, TestOn U (a j)) ∧ (∀ j, (v j).length < n) ∧
      ∀ f, Test f → ∀ x ∈ U, A f x = ∑ j, a j x * jet b (v j) f x := by
  obtain ⟨J,F,a,v,ha,hv,he⟩ := h
  let e := (Fintype.equivFin J).symm
  refine ⟨_,fun i => a (e i),fun i => v (e i),fun i => ha _,fun i => hv _,?_⟩
  intro f hf x hx
  exact (he f hf x hx).trans (e.sum_comp (fun j => a j x * jet b (v j) f x)).symm

end Cutoff

namespace Cutoff
variable {I : Type} [Fintype I]
    {U : Set E} {n : ℕ} {a : I → E → ℝ} {v : I → List ι} {A : (E → ℝ) → E → ℝ}

def total (a : I → E → ℝ) (v : I → List ι) (f : E → ℝ) (x : E) : ℝ :=
  ∑ j, a j x * jet b (v j) f x

theorem total_diff (ha : ∀ i, TestOn U (a i)) (v : I → List ι)
    {f : E → ℝ} (hf : Test f) (x : E) :
    DifferentiableAt ℝ (total b a v f) x := by
  unfold total
  exact DifferentiableAt.fun_sum fun j _ =>
    ((ha j).1.1.differentiable (by simp) x).mul ((hf.jet b (v j)).1.differentiable (by simp) x)

theorem total_derivative (ha : ∀ j, TestOn U (a j)) (v : I → List ι)
    {f : E → ℝ} (hf : Test f) (i : ι) (x : E) :
    fderiv ℝ (total b a v f) x (b i) =
      total b a (fun j => i :: v j) f x + total b (fun j => jet b [i] (a j)) v f x := by
  have hd (j : I) (_ : j ∈ Finset.univ) :
      DifferentiableAt ℝ (fun y => a j y * jet b (v j) f y) x :=
    ((ha j).1.1.differentiable (by simp) x).mul ((hf.jet b (v j)).1.differentiable (by simp) x)
  unfold total
  rw [fderiv_fun_sum hd,sum_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_fun_mul ((ha j).1.1.differentiable (by simp) x)
    ((hf.jet b (v j)).1.differentiable (by simp) x),add_apply,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    mul_comm (jet b (v j) f x)]
  rfl

/-- The order-n part of an operator in a fixed real basis on U. -/
def Principal (U : Set E) (n : ℕ) (A : (E → ℝ) → E → ℝ)
    (a : I → E → ℝ) (v : I → List ι) : Prop :=
  (∀ j, TestOn U (a j)) ∧ (∀ j, (v j).length = n) ∧
    Below b U n (fun f x => A f x - total b a v f x)

variable {b}

theorem Below.total_of (ha : ∀ j, TestOn U (a j)) (hv : ∀ j, (v j).length < n) :
    Below b U n (total b a v) :=
  ⟨I,inferInstance,a,v,ha,hv,fun _ _ _ _ => rfl⟩

theorem Principal.below (h : Principal b U n A a v) : Below b U (n+1) A := by
  have h₀ : Below b U (n+1) (total b a v) :=
    Below.total_of h.1 (fun j => by rw [h.2.1 j]; simp)
  refine ((h.2.2.mono (Nat.le_succ _)).add h₀).congr ?_
  intro f _ x _
  exact sub_add_cancel _ _

theorem Principal.derivative (h : Principal b U n A a v) (hU : IsOpen U) (i : ι) :
    Principal b U (n+1) (fun f => jet b [i] (A f)) a (fun j => i :: v j) := by
  obtain ⟨ha,hv,J,F,c,w,hc,hw,he⟩ := h
  refine ⟨ha,fun j => by simp [hv],?_⟩
  have h₁ : Below b U (n+1) (total b (fun j => jet b [i] (a j)) v) :=
    Below.total_of (fun j => (ha j).coordinate b i) (fun j => by rw [hv j]; simp)
  have h₂ : Below b U (n+1) (total b c (fun j => i :: w j)) :=
    Below.total_of hc (fun j => by simpa using hw j)
  have h₃ : Below b U (n+1) (total b (fun j => jet b [i] (c j)) w) :=
    Below.total_of (fun j => (hc j).coordinate b i) (fun j => (hw j).trans_le (Nat.le_succ _))
  refine (h₁.add (h₂.add h₃)).congr ?_
  intro f hf x hx
  have e : A f =ᶠ[𝓝 x] total b a v f + total b c w f := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [Pi.add_apply,add_comm]
    exact sub_eq_iff_eq_add.mp (he f hf y hy)
  change _ = fderiv ℝ (A f) x (b i) - _
  rw [e.fderiv_eq,fderiv_add (total_diff b ha v hf x) (total_diff b hc w hf x),
    add_apply,total_derivative b ha v hf i,total_derivative b hc w hf i]
  abel


variable [Fintype ι] {P R : ι → ι → E → ℝ} {Q S : ι → E → ℝ}
    {χ : E → ℝ}

theorem Principal.apply_second (h : Principal b U n A a v) (hU : IsOpen U)
    (hP : ∀ i j, ContDiffOn ℝ ∞ (P i j) U) (hQ : ∀ i, ContDiffOn ℝ ∞ (Q i) U) :
    Principal b U (n+2) (fun f => second b P Q (A f))
      (fun p : ι × ι × I => fun x => P p.1 p.2.1 x * a p.2.2 x)
      (fun p => p.2.1 :: p.1 :: v p.2.2) := by
  refine ⟨fun p => (h.1 p.2.2).coefficient hU (hP _ _),fun p => by simp [h.2.1],?_⟩
  have hd (i j : ι) := (((h.derivative hU i).derivative hU j).2.2).coefficient hU (hP i j)
  have he (i : ι) := (h.derivative hU i).below.coefficient hU (hQ i)
  refine (Below.sum fun i => (Below.sum (hd i)).add (he i)).congr ?_
  intro f _ x _
  have e (i j : ι) : jet b [j] (jet b [i] (A f)) = jet b [j,i] (A f) := rfl
  simp only [e,second,total,Fintype.sum_prod_type,mul_sub,Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,mul_assoc]
  abel

omit [Fintype ι] in
theorem principal_cutoff (hχ : TestOn U χ) :
    Principal b U 0 (fun f => χ * f) (fun _ : Unit => χ) (fun _ => []) := by
  refine ⟨fun _ => hχ,fun _ => rfl,?_⟩
  refine (Below.zero (b := b) (U := U) (n := 0)).congr ?_
  intro f _ x _
  simp [total,jet]

theorem fourth_remainder (hU : IsOpen U)
    (hP : ∀ i j, ContDiffOn ℝ ∞ (P i j) U) (hQ : ∀ i, ContDiffOn ℝ ∞ (Q i) U)
    (hR : ∀ i j, ContDiffOn ℝ ∞ (R i j) U) (hS : ∀ i, ContDiffOn ℝ ∞ (S i) U)
    (hχ : TestOn U χ) :
    Below b U 4 (fun f x => fourth b P Q R S (χ*f) x -
      ∑ i, ∑ j, ∑ k, ∑ l, χ x * (P i j x * P k l x) * jet b [j,i,l,k] f x) := by
  have h := principal_cutoff (b := b) hχ
  have h₄ := ((h.apply_second hU hP hQ).apply_second hU hP hQ).2.2
  have h₂ := ((h.apply_second hU hR hS).below.mono (show 0+2+1 ≤ 4 by decide)).coefficient
    hU (contDiffOn_const (c := (2:ℝ)))
  refine (h₄.add h₂).congr ?_
  intro f _ x _
  simp only [fourth,total,Fintype.sum_prod_type,Fintype.sum_unique]
  rw [sub_add_eq_add_sub]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem shift_square {f : E → ℝ} (hf : Test f) (x : E) :
    op b f x = f x - 2 * (∑ i, jet b [i,i] f x) + ∑ i, ∑ k, jet b [i,i,k,k] f x := by
  have hs (i : ι) : jet b [i,i] (shift b f) = shift b (jet b [i,i] f) := by
    change jet b [i] (jet b [i] (shift b f)) = _
    rw [jet_shift b hf,jet_shift b (hf.jet b [i])]
    rfl
  change (f x - ∑ i, jet b [i,i] f x) - (∑ i, jet b [i,i] (shift b f) x) = _
  simp only [hs]
  simp only [shift,Pi.sub_apply,lap,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i k => jet b [k,k] (jet b [i,i] f) x)]
  have h (i k : ι) : jet b [i,i] (jet b [k,k] f) x = jet b [i,i,k,k] f x := rfl
  simp only [h]
  ring

theorem op_remainder (hU : IsOpen U) (hχ : TestOn U χ) :
    Below b U 4 (fun f x => χ x * op b f x -
      ∑ i, ∑ k, χ x * jet b [i,i,k,k] f x) := by
  have h₀ := Below.term (b := b) (n := 4) hχ [] (by simp)
  have h₂ (i : ι) := Below.term (b := b) (n := 4) hχ [i,i] (by simp)
  refine (h₀.sub hU ((Below.sum h₂).coefficient hU (contDiffOn_const (c := (2:ℝ))))).congr ?_
  intro f hf x _
  change χ x * f x - 2 * (∑ i, χ x * jet b [i,i] f x) = _
  rw [shift_square (b := b) hf x,mul_add,mul_sub]
  simp only [mul_left_comm (χ x) 2,Finset.mul_sum,add_sub_cancel_right]

theorem diagonal [DecidableEq ι] (f : E → ℝ) (x : E) (c : ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, c * (if i=j ∧ k=l then (1:ℝ) else 0) *
      jet b [j,i,l,k] f x) = ∑ i, ∑ k, c * jet b [i,i,k,k] f x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

end Cutoff

open Cutoff

/-- Separating the order-four terms of the localized equation. All lower-order
coefficients are fixed smooth tests supported in U, independent of f. -/
theorem cutoff_expansion [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    {U : Set E} (hU : IsOpen U) {P R : ι → ι → E → ℝ} {Q S : ι → E → ℝ}
    (hP : ∀ i j, ContDiffOn ℝ ∞ (P i j) U) (hQ : ∀ i, ContDiffOn ℝ ∞ (Q i) U)
    (hR : ∀ i j, ContDiffOn ℝ ∞ (R i j) U) (hS : ∀ i, ContDiffOn ℝ ∞ (S i) U)
    {χ : E → ℝ} (hχ : TestOn U χ) :
    ∃ (m : ℕ) (a : Fin m → E → ℝ) (w : Fin m → List ι),
      (∀ t, TestOn U (a t)) ∧ (∀ t, (w t).length ≤ 3) ∧
      ∀ f, Test f → ∀ x ∈ U, χ x * op b f x - fourth b P Q R S (χ*f) x =
        (∑ i, ∑ j, ∑ k, ∑ l,
          χ x * ((if i=j ∧ k=l then 1 else 0) - P i j x * P k l x) * jet b [j,i,l,k] f x) +
            ∑ t, a t x * jet b (w t) f x := by
  obtain ⟨m,a,w,ha,hw,he⟩ := ((op_remainder (b := b) hU hχ).sub hU
    (fourth_remainder hU hP hQ hR hS hχ)).enumerate
  refine ⟨m,a,w,ha,fun t => Nat.le_of_lt_succ (hw t),?_⟩
  intro f hf x hx
  rw [← he f hf x hx]
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,Cutoff.diagonal]
  abel

end ComplexFiberBundle.Analysis.Elliptic.Bessel
end
