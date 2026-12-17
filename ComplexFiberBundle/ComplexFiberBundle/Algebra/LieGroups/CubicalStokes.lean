import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# Cubical intermediate values by mod-two summation

This is the combinatorial step in the finite-dimensional fixed-point
argument for maximality of the compact subgroup in a contractible quotient.
It handles every grid size and dimension. The compactness limit and the
application to the homogeneous space are separate.
-/

namespace ComplexFiberBundle.Algebra.LieGroups
namespace Cubical

variable {n N : ℕ}
abbrev Grid (n : ℕ) := Fin n → ℕ
abbrev Bit := ZMod 2
abbrev Cochain (n : ℕ) := Finset (Fin n) → Grid n → Bit

/-- Forward displacement in a single lattice direction. -/
def move (x : Grid n) (i : Fin n) (k : ℕ) : Grid n := x + Pi.single i k

@[simp] theorem move_same (x : Grid n) (i : Fin n) (k : ℕ) :
    move x i k i = x i + k := by simp [move]

theorem move_other (x : Grid n) {i j : Fin n} (k : ℕ) (h : j ≠ i) :
    move x i k j = x j := by simp [move,h]

@[simp] theorem move_zero (x : Grid n) (i : Fin n) : move x i 0 = x := by simp [move]

theorem move_add (x : Grid n) (i : Fin n) (k m : ℕ) :
    move (move x i k) i m = move x i (k+m) := by simp [move,Pi.single_add,add_assoc]

theorem move_comm (x : Grid n) (i j : Fin n) (k m : ℕ) :
    move (move x i k) j m = move (move x j m) i k := by simp [move,add_right_comm]

/-- Cubical coboundary with coefficients modulo two. -/
def delta (F : Cochain n) : Cochain n := fun A x =>
  ∑ i ∈ A, (F (A.erase i) (move x i 1) - F (A.erase i) x)

theorem delta_delta (F : Cochain n) (A : Finset (Fin n)) (x : Grid n) :
    delta (delta F) A x = 0 := by
  simp only [delta, ← Finset.sum_sub_distrib]
  rw [Finset.sum_sigma' (σ := fun _ => Fin n)]
  refine Finset.sum_involution (fun z _ => ⟨z.2,z.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _
    dsimp
    have h : (A.erase j).erase i = (A.erase i).erase j := by
      ext
      simp only [Finset.mem_erase]
      tauto
    rw [h, move_comm x j i 1 1]
    have eq : ∀ a b c d : Bit, (a - b - (c - d)) + (a - c - (b - d)) = 0 := by
      intro a b c d
      rw [show a - c - (b - d) = a - b - (c - d) from by ring,CharTwo.add_self_eq_zero]
    exact eq _ _ _ _
  · rintro ⟨i,j⟩ h _ h'
    exact (Finset.mem_erase.mp (Finset.mem_sigma.mp h).2).1 (congrArg Sigma.fst h')
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp h
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    exact Finset.mem_sigma.mpr ⟨hj,Finset.mem_erase.mpr ⟨hne.symm,hi⟩⟩
  · intros
    rfl

variable (u : Fin n → Grid n → Bit)

/-- The product of the label coboundaries in list order. -/
def weight : List (Fin n) → Cochain n
  | [] => fun _ _ => 1
  | a :: l => delta (fun A x => u a x * weight l A x)

theorem weight_closed (l : List (Fin n)) (A : Finset (Fin n)) (x : Grid n) :
    delta (weight u l) A x = 0 := by
  cases l with
  | nil => simp [delta,weight]
  | cons a l => exact delta_delta _ A x

theorem weight_cons (a : Fin n) (l : List (Fin n)) (A : Finset (Fin n)) (x : Grid n) :
    weight u (a :: l) A x =
      ∑ i ∈ A, (u a (move x i 1) - u a x) * weight u l (A.erase i) (move x i 1) := by
  rw [weight,delta]
  have h := weight_closed u l A x
  rw [delta] at h
  rw [← add_zero (∑ i ∈ A, _ * _), ← mul_zero (u a x), ← h, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Vertices of the unit cube with origin x and directions A. -/
def Vertex (A : Finset (Fin n)) (x p : Grid n) : Prop :=
  ∀ j, x j ≤ p j ∧ p j ≤ x j + if j ∈ A then 1 else 0

theorem vertex_origin (A : Finset (Fin n)) (x : Grid n) : Vertex A x x := by
  intro j
  exact ⟨le_rfl,Nat.le_add_right _ _⟩

theorem vertex_face {A : Finset (Fin n)} {x p : Grid n} {i : Fin n} (hi : i ∈ A)
    (h : Vertex (A.erase i) (move x i 1) p) : Vertex A x p := by
  intro j
  specialize h j
  by_cases he : j = i
  · subst j
    simp [hi] at h ⊢
    omega
  · simp [he,move_other _ _ he] at h
    omega

theorem vertex_fixed {A : Finset (Fin n)} {x p : Grid n} {i : Fin n} (hi : i ∉ A)
    (h : Vertex A x p) : p i = x i := by
  specialize h i
  simp [hi] at h
  omega

/-- A nonzero weight requires a change of every label in l
between two vertices of the same cube. -/
theorem weight_changes {l : List (Fin n)} {A : Finset (Fin n)} {x : Grid n}
    (h : weight u l A x ≠ 0) (a : Fin n) (ha : a ∈ l) :
    ∃ p q, Vertex A x p ∧ Vertex A x q ∧ u a p ≠ u a q := by
  induction l generalizing A x with
  | nil => simp at ha
  | cons b l ih =>
    rw [weight_cons] at h
    obtain ⟨i,hi,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hd := left_ne_zero_of_mul hw
    have hw := right_ne_zero_of_mul hw
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨_,_,vertex_face hi (vertex_origin _ _),vertex_origin _ _,sub_ne_zero.mp hd⟩
    · obtain ⟨p,q,hp,hq,hpq⟩ := ih hw ha
      exact ⟨p,q,vertex_face hi hp,vertex_face hi hq,hpq⟩

theorem weight_on_face {l : List (Fin n)} {A : Finset (Fin n)} {x : Grid n}
    {i : Fin n} (hi : i ∈ l) (hi' : i ∉ A) {c : Bit}
    (hf : ∀ p : Grid n, p i = x i → u i p = c) : weight u l A x = 0 := by
  by_contra h
  obtain ⟨p,q,hp,hq,hpq⟩ := weight_changes u h i hi
  exact hpq ((hf p (vertex_fixed hi' hp)).trans (hf q (vertex_fixed hi' hq)).symm)

/-- Sum over base points of a grid box, allowing inactive coordinates
to be fixed at arbitrary values. -/
def boxSum (N : ℕ) : List (Fin n) → (Grid n → Bit) → Grid n → Bit
  | [], f, x => f x
  | i :: l, f, x => ∑ k ∈ Finset.range N, boxSum N l f (move x i k)

theorem boxSum_perm {l r : List (Fin n)} (h : l.Perm r) (f : Grid n → Bit) (x : Grid n) :
    boxSum N l f x = boxSum N r f x := by
  induction h generalizing x with
  | nil => rfl
  | cons _ _ ih => simp only [boxSum,ih]
  | swap i j l =>
    simp only [boxSum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl
      (fun _ _ => congrArg _ (move_comm _ _ _ _ _)))
  | trans _ _ ih ih' => exact (ih x).trans (ih' x)

theorem boxSum_sub (l : List (Fin n)) (f g : Grid n → Bit) (x : Grid n) :
    boxSum N l (fun y => f y - g y) x = boxSum N l f x - boxSum N l g x := by
  induction l generalizing x with
  | nil => rfl
  | cons _ _ ih => simp only [boxSum,ih,Finset.sum_sub_distrib]

theorem boxSum_move (l : List (Fin n)) (f : Grid n → Bit) (x : Grid n) (i : Fin n) (k : ℕ) :
    boxSum N l (fun y => f (move y i k)) x = boxSum N l f (move x i k) := by
  induction l generalizing x with
  | nil => rfl
  | cons _ _ ih =>
    simp only [boxSum,ih]
    exact Finset.sum_congr rfl (fun _ _ => congrArg _ (move_comm _ _ _ _ _))

theorem boxSum_sum (l : List (Fin n)) (A : Finset (Fin n)) (f : Fin n → Grid n → Bit)
    (x : Grid n) :
    boxSum N l (fun y => ∑ i ∈ A, f i y) x = ∑ i ∈ A, boxSum N l (f i) x := by
  induction l generalizing x with
  | nil => rfl
  | cons _ _ ih =>
    simp only [boxSum,ih]
    exact Finset.sum_comm

theorem boxSum_diff (l : List (Fin n)) {i : Fin n} (hi : i ∈ l)
    (f : Grid n → Bit) (x : Grid n) :
    boxSum N l (fun y => f (move y i 1) - f y) x =
      boxSum N (l.erase i) f (move x i N) - boxSum N (l.erase i) f x := by
  rw [boxSum_perm (List.perm_cons_erase hi),boxSum]
  simp only [boxSum_sub,boxSum_move,move_add]
  simpa only [move_zero] using Finset.sum_range_sub
    (fun k => boxSum N (l.erase i) f (move x i k)) N

theorem boxSum_nonzero {l : List (Fin n)} (hl : l.Nodup) {f : Grid n → Bit} {x : Grid n}
    (h : boxSum N l f x ≠ 0) :
    ∃ p, (∀ i, i ∉ l → p i = x i) ∧ (∀ i ∈ l, p i < x i + N) ∧ f p ≠ 0 := by
  induction l generalizing x with
  | nil => exact ⟨x,fun _ _ => rfl,by simp,h⟩
  | cons a l ih =>
    rw [boxSum] at h
    obtain ⟨k,hk,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨p,hp,hq,h⟩ := ih hl h
    refine ⟨p,?_,?_,h⟩
    · intro i hi
      simp at hi
      rw [hp i hi.2,move_other _ _ hi.1]
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · rw [hp _ ha,move_same]
        exact Nat.add_lt_add_left (Finset.mem_range.mp hk) _
      · have hne : i ≠ a := by rintro rfl; contradiction
        simpa only [move_other _ _ hne] using hq i hi

theorem boxSum_congr {l : List (Fin n)} (hl : l.Nodup) {f g : Grid n → Bit} {x : Grid n}
    (h : ∀ p, (∀ i, i ∉ l → p i = x i) → f p = g p) :
    boxSum N l f x = boxSum N l g x := by
  by_contra hn
  replace hn := sub_ne_zero.mpr hn
  rw [← boxSum_sub] at hn
  obtain ⟨p,hp,_,hp'⟩ := boxSum_nonzero hl hn
  exact hp' (sub_eq_zero.mpr (h p hp))

theorem boxSum_zero {l : List (Fin n)} (hl : l.Nodup) {f : Grid n → Bit} {x : Grid n}
    (h : ∀ p, (∀ i, i ∉ l → p i = x i) → f p = 0) : boxSum N l f x = 0 := by
  by_contra hn
  obtain ⟨p,hp,_,hp'⟩ := boxSum_nonzero hl hn
  exact hp' (h p hp)

/-- Discrete Stokes formula, summed over directions. -/
theorem stokes (l : List (Fin n)) (F : Cochain n) (x : Grid n) :
    boxSum N l (delta F l.toFinset) x =
    ∑ i ∈ l.toFinset, (boxSum N (l.erase i) (F (l.toFinset.erase i)) (move x i N) -
                       boxSum N (l.erase i) (F (l.toFinset.erase i)) x) := by
  change boxSum N l (fun y => ∑ i ∈ l.toFinset,
    (F (l.toFinset.erase i) (move y i 1) - F (l.toFinset.erase i) y)) x = _
  rw [boxSum_sum]
  exact Finset.sum_congr rfl fun i hi => boxSum_diff l (List.mem_toFinset.mp hi) _ x


/-- Faces normal to a label in l contribute zero when that label is
constant on the face. -/
theorem side_vanish {a i : Fin n} {l : List (Fin n)} (h : (a :: l).Nodup) (hi : i ∈ l)
    {x : Grid n} {c : Bit} (hf : ∀ p : Grid n, p i = x i → u i p = c) :
    boxSum N ((a :: l).erase i)
      (fun y => u a y * weight u l ((a :: l).toFinset.erase i) y) x = 0 := by
  apply boxSum_zero (h.erase i)
  intro p hp
  have hpi : p i = x i := hp i h.not_mem_erase
  have hw := weight_on_face u (x:=p) hi (Finset.notMem_erase i (a :: l).toFinset)
    (fun q hq => hf q (hq.trans hpi))
  rw [hw,mul_zero]

/-- Each opposite-face labeling has mod-two degree one. -/
theorem degree_one (hl : ∀ i x, x i = 0 → u i x = 0)
    (hh : ∀ i x, x i = N → u i x = 1)
    (l : List (Fin n)) (h : l.Nodup) (x : Grid n) (hx : ∀ i ∈ l, x i = 0) :
    boxSum N l (weight u l l.toFinset) x = 1 := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha,hl'⟩ := List.nodup_cons.mp h
    have hx0 := hx a List.mem_cons_self
    rw [weight,stokes,Finset.sum_eq_single_of_mem a
      (List.mem_toFinset.mpr List.mem_cons_self)]
    · have ha' : a ∉ l.toFinset := by simpa using ha
      simp only [List.erase_cons_head,List.toFinset_cons,Finset.erase_insert ha']
      have low : boxSum N l (fun y => u a y * weight u l l.toFinset y) x = 0 := by
        apply boxSum_zero hl'
        intro p hp
        rw [hl a p ((hp a ha).trans hx0),zero_mul]
      rw [low,sub_zero]
      have top : boxSum N l (fun y => u a y * weight u l l.toFinset y) (move x a N) =
          boxSum N l (weight u l l.toFinset) (move x a N) := by
        apply boxSum_congr hl'
        intro p hp
        rw [hh a p (by rw [hp a ha,move_same,hx0,zero_add]),one_mul]
      rw [top]
      apply ih hl'
      intro i hi
      have hne : i ≠ a := by rintro rfl; contradiction
      rw [move_other _ _ hne]
      exact hx i (List.mem_cons_of_mem _ hi)
    · intro i hi hne
      have hi' := List.mem_toFinset.mp hi
      have hil := (List.mem_cons.mp hi').resolve_left hne
      have hx' := hx i hi'
      have eq : move x i N i = N := by rw [move_same,hx',zero_add]
      rw [side_vanish u h hil (x := move x i N) (fun p hp => hh i p (hp.trans eq)),
          side_vanish u h hil (x := x) (fun p hp => hl i p (hp.trans hx')),sub_zero]

end Cubical

open Cubical in
/-- A cubical intermediate-value lemma. Each component of the labeling
changes somewhere on a single unit cell, in any finite dimension. -/
theorem cubicalStokes {n N : ℕ} (_hN : 0 < N) (u : Fin n → (Fin n → ℕ) → ZMod 2)
    (hl : ∀ i x, x i = 0 → u i x = 0) (hh : ∀ i x, x i = N → u i x = 1) :
    ∃ x : Fin n → ℕ, (∀ i, x i < N) ∧ ∀ i, ∃ p q : Fin n → ℕ,
      (∀ j, x j ≤ p j ∧ p j ≤ x j + 1) ∧ (∀ j, x j ≤ q j ∧ q j ≤ x j + 1) ∧
      u i p ≠ u i q := by
  let l := (Finset.univ : Finset (Fin n)).toList
  have hall (i : Fin n) : i ∈ l := by simp [l]
  have hd : l.Nodup := Finset.nodup_toList _
  have he := degree_one u hl hh l hd 0 (fun _ _ => rfl)
  obtain ⟨x,_,hx,h⟩ := boxSum_nonzero hd (ne_zero_of_eq_one he)
  refine ⟨x,fun i => ?_,?_⟩
  · simpa using hx i (hall i)
  · intro i
    obtain ⟨p,q,hp,hq,hpq⟩ := weight_changes u h i (hall i)
    exact ⟨p,q,by simpa [Vertex,l] using hp,by simpa [Vertex,l] using hq,hpq⟩

end ComplexFiberBundle.Algebra.LieGroups
