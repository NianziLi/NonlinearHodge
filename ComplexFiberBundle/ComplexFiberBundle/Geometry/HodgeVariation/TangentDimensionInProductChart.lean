import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace NzLean.VariationNonabelianHodgeStructure

noncomputable section

open scoped Manifold ContDiff Topology

/- Nonlinear harmonic bundles, proof of Lemma 6.31, around line 2841.
   This is the dimension comparison for the local product homeomorphism
   used before concluding that the differential is invertible.
   We prove the required invariance of dimension by a cubical parity
   argument and shifted grids in the target coordinate space. -/

/- Boolean addition represents addition modulo two. -/
private def bitSum : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

private lemma bit_left (a : Bool) : bitSum false a = a := rfl

private lemma bit_right (a : Bool) : bitSum a false = a := by
  cases a <;> rfl

private lemma bit_diag (a : Bool) : bitSum a a = false := by
  cases a <;> rfl

private lemma bit_mix (a b c d : Bool) :
    bitSum (bitSum a b) (bitSum c d) =
      bitSum (bitSum a c) (bitSum b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma bit_prism (a b c d e f : Bool) :
    bitSum (bitSum a (bitSum b c)) (bitSum d (bitSum (bitSum e b) f)) =
      bitSum (bitSum e a) (bitSum d (bitSum c f)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

private lemma bit_sweep (a b c d e : Bool) :
    bitSum (bitSum (bitSum a b) c) (bitSum (bitSum b d) e) =
      bitSum (bitSum a d) (bitSum c e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

private abbrev Cochain (X : Type*) := List X → Bool

variable {X : Type*} {Y : Type*}

/- The coboundary sums over the lists obtained by deleting one vertex.
   Its square vanishes because each pair of deletions occurs twice. -/
private def cob : Cochain X → List X → Bool
  | _, [] => false
  | f, x :: t => bitSum (f t) (cob (fun s => f (x :: s)) t)

private lemma cob_zero (t : List X) : cob (fun _ => false) t = false := by
  induction t with
  | nil => rfl
  | cons x t ih => simp only [cob, bit_left, ih]

private lemma cob_add (f g : Cochain X) (t : List X) :
    cob (fun s => bitSum (f s) (g s)) t = bitSum (cob f t) (cob g t) := by
  induction t generalizing f g with
  | nil => rfl
  | cons x t ih =>
    simp only [cob]
    rw [ih (fun s => f (x :: s)) (fun s => g (x :: s))]
    exact bit_mix _ _ _ _

private lemma cob_map (a : X → Y) (f : Cochain Y) (t : List X) :
    cob (fun s => f (s.map a)) t = cob f (t.map a) := by
  induction t generalizing f with
  | nil => rfl
  | cons x t ih =>
    simp only [cob, List.map_cons]
    rw [ih (fun s => f (a x :: s))]

private lemma cob_cob (f : Cochain X) (t : List X) : cob (cob f) t = false := by
  induction t generalizing f with
  | nil => rfl
  | cons x t ih =>
    let g : Cochain X := fun s => f (x :: s)
    change bitSum (cob f t) (cob (fun s => bitSum (f s) (cob g s)) t) = false
    rw [cob_add f (cob g), ih g, bit_right, bit_diag]

private lemma cob_congr (f g : Cochain X) (t : List X)
    (h : ∀ s : List X, (∀ y ∈ s, y ∈ t) → f s = g s) :
    cob f t = cob g t := by
  induction t generalizing f g with
  | nil => rfl
  | cons x t ih =>
    have e : f t = g t := h t (fun y hy => List.mem_cons.mpr (Or.inr hy))
    have d : cob (fun s => f (x :: s)) t = cob (fun s => g (x :: s)) t := by
      refine ih _ _ ?_
      intro s hs
      apply h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · simp
      · exact List.mem_cons.mpr (Or.inr (hs y hy'))
    exact congrArg₂ bitSum e d

private lemma cob_vanish (f : Cochain X) (t : List X)
    (h : ∀ s : List X, (∀ y ∈ s, y ∈ t) → f s = false) :
    cob f t = false :=
  (cob_congr f (fun _ => false) t h).trans (cob_zero t)

/- The prism over a simplex consists of the successive simplices
   obtained by changing from the lower copy to the upper copy at
   each vertex. The prism identity cancels the internal faces. -/
private def prism (a b : X → Y) : Cochain Y → List X → Bool
  | _, [] => false
  | f, x :: t => bitSum (f (a x :: b x :: t.map b))
      (prism a b (fun s => f (a x :: s)) t)

private lemma prism_add (a b : X → Y) (f g : Cochain Y) (t : List X) :
    prism a b (fun s => bitSum (f s) (g s)) t =
      bitSum (prism a b f t) (prism a b g t) := by
  induction t generalizing f g with
  | nil => rfl
  | cons x t ih =>
    simp only [prism]
    rw [ih (fun s => f (a x :: s)) (fun s => g (a x :: s))]
    exact bit_mix _ _ _ _

private lemma prism_cob (a b : X → Y) (f : Cochain Y) (t : List X) :
    prism a b (cob f) t =
      bitSum (bitSum (f (t.map a)) (f (t.map b))) (cob (prism a b f) t) := by
  induction t generalizing f with
  | nil =>
    change false = bitSum (bitSum (f []) (f [])) false
    simp only [bit_diag]
  | cons x t ih =>
    let g : Cochain Y := fun s => f (a x :: s)
    let k : Cochain Y := fun s => g (b x :: s)
    change
      bitSum (bitSum (f (b x :: t.map b)) (bitSum (g (t.map b)) (cob k (t.map b))))
        (prism a b (fun s => bitSum (f s) (cob g s)) t) =
      bitSum (bitSum (g (t.map a)) (f (b x :: t.map b)))
        (bitSum (prism a b f t)
          (cob (fun s => bitSum (k (s.map b)) (prism a b g s)) t))
    rw [prism_add a b f (cob g), ih g,
      cob_add (fun s => k (s.map b)) (prism a b g), cob_map b k]
    exact bit_prism _ _ _ _ _ _

private lemma prism_ne (a b : X → Y) (f : Cochain Y) (t : List X)
    (h : prism a b f t ≠ false) :
    ∃ q : List Y, f q ≠ false ∧ ∀ y ∈ q, ∃ x ∈ t, y = a x ∨ y = b x := by
  induction t generalizing f with
  | nil => exact (h rfl).elim
  | cons x t ih =>
    by_cases h0 : f (a x :: b x :: t.map b) = false
    · rw [prism, h0, bit_left] at h
      obtain ⟨q, hq, hm⟩ := ih (fun s => f (a x :: s)) h
      refine ⟨a x :: q, hq, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with e | hy'
      · exact ⟨x, by simp, Or.inl e⟩
      · obtain ⟨z, hz, he⟩ := hm y hy'
        exact ⟨z, List.mem_cons.mpr (Or.inr hz), he⟩
    · refine ⟨a x :: b x :: t.map b, h0, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with e | hy'
      · exact ⟨x, by simp, Or.inl e⟩
      rcases List.mem_cons.mp hy' with e | hy''
      · exact ⟨x, by simp, Or.inr e⟩
      obtain ⟨z, hz, he⟩ := List.mem_map.mp hy''
      exact ⟨z, List.mem_cons.mpr (Or.inr hz), Or.inr he.symm⟩

private def sweep (a : ℕ → X → Y) : ℕ → Cochain Y → List X → Bool
  | 0, _, _ => false
  | k + 1, f, t => bitSum (sweep a k f t) (prism (a k) (a (k + 1)) f t)

private lemma sweep_nil (a : ℕ → X → Y) (k : ℕ) (f : Cochain Y) :
    sweep a k f [] = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sweep, ih, prism, bit_left]

private lemma sweep_add (a : ℕ → X → Y) (k : ℕ) (f g : Cochain Y) (t : List X) :
    sweep a k (fun s => bitSum (f s) (g s)) t =
      bitSum (sweep a k f t) (sweep a k g t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sweep, ih, prism_add]
    exact bit_mix _ _ _ _

private lemma sweep_cob (a : ℕ → X → Y) (k : ℕ) (f : Cochain Y) (t : List X) :
    sweep a k (cob f) t =
      bitSum (bitSum (f (t.map (a 0))) (f (t.map (a k)))) (cob (sweep a k f) t) := by
  induction k with
  | zero =>
    change false = bitSum (bitSum (f (t.map (a 0))) (f (t.map (a 0))))
      (cob (fun _ => false) t)
    simp only [cob_zero, bit_diag]
  | succ k ih =>
    change bitSum (sweep a k (cob f) t) (prism (a k) (a (k + 1)) (cob f) t) =
      bitSum (bitSum (f (t.map (a 0))) (f (t.map (a (k + 1)))))
        (cob (fun s => bitSum (sweep a k f s) (prism (a k) (a (k + 1)) f s)) t)
    rw [ih, prism_cob, cob_add (sweep a k f) (prism (a k) (a (k + 1)) f)]
    exact bit_sweep _ _ _ _ _

private lemma sweep_ne (a : ℕ → X → Y) (k : ℕ) (f : Cochain Y) (t : List X)
    (h : sweep a k f t ≠ false) :
    ∃ j : ℕ, j < k ∧ ∃ q : List Y, f q ≠ false ∧
      ∀ y ∈ q, ∃ x ∈ t, y = a j x ∨ y = a (j + 1) x := by
  induction k with
  | zero => exact (h rfl).elim
  | succ k ih =>
    by_cases h0 : sweep a k f t = false
    · rw [sweep, h0, bit_left] at h
      exact ⟨k, Nat.lt_succ_self k, prism_ne _ _ _ _ h⟩
    · obtain ⟨j, hj, hq⟩ := ih h0
      exact ⟨j, Nat.lt_succ_of_lt hj, hq⟩

private abbrev Coord (n : ℕ) := Fin n → ℝ
private abbrev cubeSet (n : ℕ) : Set (Coord n) := Set.Icc 0 1

private def putHead {n : ℕ} (r : ℝ) (x : Coord n) : Coord (n + 1) :=
  Fin.cons r x

private def slices (n N j : ℕ) : Coord n → Coord (n + 1) :=
  putHead ((j : ℝ) / (N : ℝ))

/- Iterating the prism construction triangulates the cubical grid.
   The mesh is measured in the supremum metric on the coordinate space. -/
private def boxValue (N : ℕ) : (n : ℕ) → Cochain (Coord n) → Bool
  | 0, f => f [0]
  | n + 1, f => boxValue N n (sweep (slices n N) N f)

private lemma box_add (N n : ℕ) (f g : Cochain (Coord n)) :
    boxValue N n (fun t => bitSum (f t) (g t)) =
      bitSum (boxValue N n f) (boxValue N n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : sweep (slices n N) N (fun t => bitSum (f t) (g t)) =
        (fun t => bitSum (sweep (slices n N) N f t) (sweep (slices n N) N g t)) :=
      funext (sweep_add (slices n N) N f g)
    simp only [boxValue, he]
    exact ih _ _

private lemma box_zero (N n : ℕ) : boxValue N n (fun _ => false) = false := by
  have h := box_add N n (fun _ => false) (fun _ => false)
  simpa only [bit_diag] using h

private lemma box_cob {N n : ℕ} (hN : 0 < N) (f : Cochain (Coord (n + 1))) :
    boxValue N (n + 1) (cob f) =
      bitSum (bitSum (boxValue N n (fun t => f (t.map (putHead 0))))
        (boxValue N n (fun t => f (t.map (putHead 1)))))
        (boxValue N n (cob (sweep (slices n N) N f))) := by
  have hnr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : sweep (slices n N) N (cob f) =
      (fun t : List (Coord n) =>
        bitSum (bitSum (f (t.map (putHead 0))) (f (t.map (putHead 1))))
          (cob (sweep (slices n N) N f) t)) := by
    funext t
    rw [sweep_cob]
    simp [slices, hnr]
  simp only [boxValue, he, box_add]

private lemma sweep_face {n N : ℕ} (f : Cochain (Coord (n + 1))) (i : Fin n)
    (c : ℝ) (hf : ∀ t : List (Coord (n + 1)),
      (∀ y ∈ t, y i.succ = c) → f t = false)
    (l : List (Coord n)) (hl : ∀ x ∈ l, x i = c) :
    sweep (slices n N) N f l = false := by
  by_contra h
  obtain ⟨j, _, t, ht, hm⟩ := sweep_ne _ _ _ _ h
  apply ht
  apply hf
  intro y hy
  obtain ⟨x, hx, he⟩ := hm y hy
  rcases he with rfl | rfl <;> simpa [slices, putHead] using hl x hx

private lemma box_cob_vanish {N : ℕ} (hN : 0 < N) (n : ℕ)
    (f : Cochain (Coord n)) (h0 : f [] = false)
    (hf : ∀ (i : Fin n) (c : ℝ), (c = 0 ∨ c = 1) →
      ∀ t : List (Coord n), (∀ x ∈ t, x i = c) → f t = false) :
    boxValue N n (cob f) = false := by
  induction n with
  | zero => simp only [boxValue, cob, h0, bit_left]
  | succ n ih =>
    have face (c : ℝ) (hc : c = 0 ∨ c = 1) :
        (fun t : List (Coord n) => f (t.map (putHead c))) = fun _ => false := by
      funext t
      apply hf 0 c hc
      intro y hy
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      simp [putHead]
    rw [box_cob hN, face 0 (Or.inl rfl), face 1 (Or.inr rfl)]
    simp only [box_zero, bit_left]
    refine ih _ (sweep_nil _ _ _) ?_
    intro i c hc
    exact sweep_face (N := N) f i c (hf i.succ c hc)

private lemma box_ne {N : ℕ} (hN : 0 < N) (n : ℕ)
    (f : Cochain (Coord n)) (h : boxValue N n f ≠ false) :
    ∃ t : List (Coord n), f t ≠ false ∧
      (∀ x ∈ t, ∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      (∀ x ∈ t, ∀ y ∈ t, ∀ i, |x i - y i| ≤ 1 / (N : ℝ)) := by
  induction n with
  | zero =>
    exact ⟨[0], h, fun _ _ i => Fin.elim0 i, fun _ _ _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    rw [boxValue] at h
    obtain ⟨l, hs, hl, hd⟩ := ih _ h
    obtain ⟨j, hj, t, ht, hm⟩ := sweep_ne _ _ _ _ hs
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    have hjr : (j : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast (show j + 1 ≤ N by omega)
    have low : 0 ≤ (j : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hn.le
    have high : (j : ℝ) / N + 1 / (N : ℝ) ≤ 1 := by
      rw [← add_div, div_le_iff₀ hn, one_mul]
      exact hjr
    have stepLe : (j : ℝ) / N ≤ (j : ℝ) / N + 1 / (N : ℝ) :=
      le_add_of_nonneg_right (one_div_pos.mpr hn).le
    have row (y : Coord (n + 1)) (hy : y ∈ t) :
        (j : ℝ) / N ≤ y 0 ∧ y 0 ≤ (j : ℝ) / N + 1 / (N : ℝ) ∧
        ∃ x ∈ l, ∀ i : Fin n, y i.succ = x i := by
      obtain ⟨x, hx, he⟩ := hm y hy
      rcases he with rfl | rfl
      · have e : slices n N j x 0 = (j : ℝ) / N := by simp [slices, putHead]
        refine ⟨e.ge, e.le.trans stepLe, x, hx, ?_⟩
        intro i
        simp [slices, putHead]
      · have e : slices n N (j + 1) x 0 = (j : ℝ) / N + 1 / (N : ℝ) := by
          simp [slices, putHead, add_div]
        refine ⟨stepLe.trans e.ge, e.le, x, hx, ?_⟩
        intro i
        simp [slices, putHead]
    refine ⟨t, ht, ?_, ?_⟩
    · intro x hx i
      obtain ⟨a, b, u, hu, eu⟩ := row x hx
      cases i using Fin.cases
      · exact ⟨low.trans a, b.trans high⟩
      · rename_i k
        rw [eu k]
        exact hl u hu k
    · intro x hx y hy i
      obtain ⟨a, b, u, hu, eu⟩ := row x hx
      obtain ⟨c, d, v, hv, ev⟩ := row y hy
      cases i using Fin.cases
      · apply abs_le.mpr
        constructor <;> linarith only [a, b, c, d]
      · rename_i k
        rw [eu k, ev k]
        exact hd u hu v hv k

/- For each coordinate choose a predicate which holds on the lower
   face and fails on the upper face. The cocycle constructed below
   vanishes on lists where any one predicate takes just one value.
   Its value on the triangulated cube is one. Passing an arbitrary map
   a to the induction lets the lower face use the ambient cochains. -/
private lemma volume_exists {N : ℕ} (hN : 0 < N) (n : ℕ)
    (P : X → Fin n → Prop) (a : Coord n → X)
    (lo : ∀ (x : Coord n) (i : Fin n), x i = 0 → P (a x) i)
    (hi : ∀ (x : Coord n) (i : Fin n), x i = 1 → ¬P (a x) i) :
    ∃ f : Cochain X, f [] = false ∧ (∀ t, cob f t = false) ∧
      (∀ (i : Fin n) (t : List X),
        ((∀ x ∈ t, P x i) ∨ (∀ x ∈ t, ¬P x i)) → f t = false) ∧
      boxValue N n (fun t => f (t.map a)) = true := by
  classical
  induction n with
  | zero =>
    refine ⟨cob (fun _ => true), rfl, cob_cob _, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · rfl
  | succ n ih =>
    let Q : X → Fin n → Prop := fun x i => P x i.succ
    let b : Coord n → X := fun x => a (putHead 0 x)
    have lo' (x : Coord n) (i : Fin n) (hx : x i = 0) : Q (b x) i :=
      lo (putHead 0 x) i.succ (by simp [putHead, hx])
    have hi' (x : Coord n) (i : Fin n) (hx : x i = 1) : ¬Q (b x) i :=
      hi (putHead 0 x) i.succ (by simp [putHead, hx])
    obtain ⟨f, f0, fc, fs, fv⟩ := ih Q b lo' hi'
    let g : Cochain X := fun t => if (∀ x ∈ t, P x 0) then f t else false
    have yes (t : List X) (h : ∀ x ∈ t, P x 0) : g t = f t := by
      simp only [g, ite_eq_left h]
    have no (t : List X) (h : ∀ x ∈ t, ¬P x 0) : g t = false := by
      cases t with
      | nil => simp [g, f0]
      | cons x t =>
        have hx : x ∈ x :: t := by simp
        have hn : ¬(∀ y ∈ x :: t, P y 0) := fun hh => h x hx (hh x hx)
        simp only [g, ite_eq_right hn]
    have tail_zero (i : Fin n) (t : List X)
        (h : (∀ x ∈ t, P x i.succ) ∨ (∀ x ∈ t, ¬P x i.succ)) :
        g t = false := by
      unfold g
      split
      · exact fs i t h
      · rfl
    refine ⟨cob g, rfl, cob_cob g, ?_, ?_⟩
    · intro i
      cases i using Fin.cases
      · intro t ht
        rcases ht with h | h
        · refine (cob_congr g f t ?_).trans (fc t)
          intro s hs
          exact yes s (fun x hx => h x (hs x hx))
        · refine cob_vanish g t ?_
          intro s hs
          exact no s (fun x hx => h x (hs x hx))
      · rename_i j
        intro t ht
        refine cob_vanish g t ?_
        intro s hs
        apply tail_zero j
        rcases ht with h | h
        · exact Or.inl (fun x hx => h x (hs x hx))
        · exact Or.inr (fun x hx => h x (hs x hx))
    · let H : Cochain (Coord (n + 1)) := fun t => g (t.map a)
      have pull : (fun t : List (Coord (n + 1)) => cob g (t.map a)) = cob H :=
        funext fun t => (cob_map a g t).symm
      have bottom : (fun t : List (Coord n) => H (t.map (putHead 0))) =
          (fun t : List (Coord n) => f (t.map b)) := by
        funext t
        change g ((t.map (putHead 0)).map a) = f (t.map b)
        rw [List.map_map]
        change g (t.map b) = f (t.map b)
        apply yes
        intro y hy
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
        exact lo (putHead 0 x) 0 (by simp [putHead])
      have topFace : (fun t : List (Coord n) => H (t.map (putHead 1))) =
          fun _ => false := by
        funext t
        change g ((t.map (putHead 1)).map a) = false
        apply no
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
        exact hi (putHead 1 v) 0 (by simp [putHead])
      have side : boxValue N n (cob (sweep (slices n N) N H)) = false := by
        refine box_cob_vanish hN n _ (sweep_nil _ _ _) ?_
        intro i c hc
        refine sweep_face (N := N) H i c ?_
        intro t ht
        change g (t.map a) = false
        apply tail_zero i
        rcases hc with rfl | rfl
        · left
          intro y hy
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact lo x i.succ (ht x hx)
        · right
          intro y hy
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact hi x i.succ (ht x hx)
      rw [pull, box_cob hN, bottom, topFace, fv, side]
      simp only [box_zero, bit_right]

/- A nonzero value supplies a small simplex on which every predicate
   changes. Any vertex can serve as the common reference point. -/
private lemma flag_corner {m : ℕ} (P : Coord m → Fin m → Prop)
    (lo : ∀ (x : Coord m) (i : Fin m), x i = 0 → P x i)
    (hi : ∀ (x : Coord m) (i : Fin m), x i = 1 → ¬P x i)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x ∈ cubeSet m, ∀ i, ∃ y ∈ cubeSet m, dist x y < ε ∧ ¬(P x i ↔ P y i) := by
  classical
  obtain ⟨N, hn⟩ := exists_nat_gt (1 / ε)
  have hr : 0 < (N : ℝ) := lt_trans (one_div_pos.mpr hε) hn
  have hN : 0 < N := by exact_mod_cast hr
  have mesh : 1 / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hr, mul_comm]
    exact (div_lt_iff₀ hε).mp hn
  obtain ⟨f, hf0, _, hfaces, hvalue⟩ := volume_exists hN m P id lo hi
  have hv : boxValue N m f = true := by
    simpa only [List.map_id] using hvalue
  have hne : boxValue N m f ≠ false := by simp [hv]
  obtain ⟨t, ht, ha, hd⟩ := box_ne hN m f hne
  obtain ⟨x, hx⟩ : ∃ x : Coord m, x ∈ t := by
    cases t with
    | nil => exact (ht hf0).elim
    | cons x t => exact ⟨x, by simp⟩
  have inside (y : Coord m) (hy : y ∈ t) : y ∈ cubeSet m :=
    ⟨fun i => (ha y hy i).1, fun i => (ha y hy i).2⟩
  refine ⟨x, inside x hx, ?_⟩
  intro i
  have changeFlag : ∃ y ∈ t, ¬(P x i ↔ P y i) := by
    by_contra h
    apply ht
    apply hfaces i
    by_cases hp : P x i
    · left
      intro y hy
      by_contra hq
      exact h ⟨y, hy, fun e => hq (e.mp hp)⟩
    · right
      intro y hy hq
      exact h ⟨y, hy, fun e => hp (e.mpr hq)⟩
  obtain ⟨y, hy, hdiff⟩ := changeFlag
  refine ⟨y, inside y hy, ?_, hdiff⟩
  refine lt_of_le_of_lt ?_ mesh
  apply (dist_pi_le_iff (one_div_pos.mpr hr).le).mpr
  intro j
  rw [Real.dist_eq]
  exact hd x hx y hy j

/- The grid indexed by i has walls at q*m+i. Integer cell indices
   also account for negative coordinates. -/
private def cell {m : ℕ} (i : Fin m) (r : ℝ) : ℤ :=
  ⌊(r - (i.val : ℝ)) / (m : ℝ)⌋

private lemma cell_bounds {m : ℕ} (i : Fin m) (r : ℝ) :
    (cell i r : ℝ) * m + i.val ≤ r ∧
    r < (cell i r : ℝ) * m + i.val + m := by
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hm : 0 < (m : ℝ) := by exact_mod_cast hm0
  have h0 : (cell i r : ℝ) ≤ (r - (i.val : ℝ)) / m := Int.floor_le _
  have h1 : (r - (i.val : ℝ)) / m < (cell i r : ℝ) + 1 := Int.lt_floor_add_one _
  have a := (le_div_iff₀ hm).mp h0
  have b := (div_lt_iff₀ hm).mp h1
  rw [add_mul, one_mul] at b
  constructor <;> linarith only [a, b]

private lemma cell_close {m : ℕ} (i : Fin m) (r t : ℝ)
    (h : cell i r = cell i t) : |r - t| < (m : ℝ) := by
  obtain ⟨a, b⟩ := cell_bounds i r
  obtain ⟨c, d⟩ := cell_bounds i t
  rw [h] at a b
  apply abs_lt.mpr
  constructor <;> linarith only [a, b, c, d]

private lemma cell_threshold {m : ℕ} (i : Fin m) (r t : ℝ)
    (hd : |r - t| < 1 / 2) (hne : cell i r ≠ cell i t) :
    ∃ q : ℤ, ⌊r + 1 / 2⌋ = q * (m : ℤ) + (i.val : ℤ) := by
  have jump (u v : ℝ) (h : cell i u < cell i v) :
      u < (cell i v : ℝ) * m + i.val := by
    have hq : (cell i u : ℝ) + 1 ≤ (cell i v : ℝ) := by
      exact_mod_cast (show cell i u + 1 ≤ cell i v by omega)
    have hm := mul_le_mul_of_nonneg_right hq (show 0 ≤ (m : ℝ) from Nat.cast_nonneg _)
    rw [add_mul, one_mul] at hm
    linarith only [(cell_bounds i u).2, hm]
  obtain ⟨a, b⟩ := abs_lt.mp hd
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨cell i t, ?_⟩
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith only [a, b, (cell_bounds i t).1, jump r t h]
  · refine ⟨cell i r, ?_⟩
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith only [a, b, (cell_bounds i r).1, jump t r h]

private lemma cell_index {m : ℕ} (i j : Fin m) (a b : ℤ)
    (h : a * (m : ℤ) + (i.val : ℤ) = b * (m : ℤ) + (j.val : ℤ)) : i = j := by
  have sep (p q : ℤ) (u v : Fin m) (hpq : p < q) :
      p * (m : ℤ) + (u.val : ℤ) < q * (m : ℤ) + (v.val : ℤ) := by
    have h' : p + 1 ≤ q := by omega
    have hh := mul_le_mul_of_nonneg_right h' (show 0 ≤ (m : ℤ) by omega)
    rw [add_mul, one_mul] at hh
    have hu := u.isLt
    omega
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (ne_of_lt (sep a b i j hab) h).elim
  · subst b
    apply Fin.ext
    omega
  · exact (ne_of_lt (sep b a j i hab) h.symm).elim

private lemma coord_dist_le {n : ℕ} (x y : Coord n) (i : Fin n) :
    dist (x i) (y i) ≤ dist x y := by
  have h : ∀ j, dist (x j) (y j) ≤ dist x y :=
    (dist_pi_le_iff (show 0 ≤ dist x y from dist_nonneg)).mp (le_refl (dist x y))
  exact h i

/- A predicate records whether a grid cell meets the lower face in
   the given direction. At the common reference point every direction
   requires a crossing in some target coordinate. The shifts force
   those target coordinates to be distinct. -/
private lemma grid_bound {m n : ℕ} (A : Coord m → Coord n)
    (same : ∀ (i : Fin m) (x y : Coord m), x ∈ cubeSet m → y ∈ cubeSet m →
      (∀ j, cell i (A x j) = cell i (A y j)) → dist x y < 1)
    (ε : ℝ) (hε : 0 < ε)
    (near : ∀ x ∈ cubeSet m, ∀ y ∈ cubeSet m, dist x y < ε →
      ∀ j, |A x j - A y j| < 1 / 2) : m ≤ n := by
  classical
  let P (x : Coord m) (i : Fin m) : Prop :=
    if x ∈ cubeSet m then
      ∃ u ∈ cubeSet m, u i = 0 ∧ ∀ j : Fin n, cell i (A u j) = cell i (A x j)
    else x i = 0
  have low (x : Coord m) (i : Fin m) (hxi : x i = 0) : P x i := by
    unfold P
    by_cases hx : x ∈ cubeSet m
    · rw [ite_eq_left hx]
      exact ⟨x, hx, hxi, fun _ => rfl⟩
    · rw [ite_eq_right hx]
      exact hxi
  have high (x : Coord m) (i : Fin m) (hxi : x i = 1) : ¬P x i := by
    unfold P
    by_cases hx : x ∈ cubeSet m
    · rw [ite_eq_left hx]
      rintro ⟨u, hu, hui, hc⟩
      have hd := lt_of_le_of_lt (coord_dist_le u x i) (same i u x hu hx hc)
      rw [Real.dist_eq, hui, hxi] at hd
      norm_num at hd
    · simp [hx, hxi]
  obtain ⟨x, hx, hall⟩ := flag_corner P low high ε hε
  have changeCell (i : Fin m) :
      ∃ j : Fin n, ∃ q : ℤ, ⌊A x j + 1 / 2⌋ = q * (m : ℤ) + (i.val : ℤ) := by
    obtain ⟨y, hy, hd, hp⟩ := hall i
    have hdiff : ∃ j : Fin n, cell i (A x j) ≠ cell i (A y j) := by
      by_contra h
      have he (j : Fin n) : cell i (A x j) = cell i (A y j) := by
        by_contra hh
        exact h ⟨j, hh⟩
      apply hp
      unfold P
      rw [ite_eq_left hx, ite_eq_left hy]
      constructor
      · rintro ⟨u, hu, hui, hc⟩
        exact ⟨u, hu, hui, fun j => (hc j).trans (he j)⟩
      · rintro ⟨u, hu, hui, hc⟩
        exact ⟨u, hu, hui, fun j => (hc j).trans (he j).symm⟩
    obtain ⟨j, hj⟩ := hdiff
    exact ⟨j, cell_threshold i _ _ (near x hx y hy hd j) hj⟩
  let J (i : Fin m) : Fin n := Classical.choose (changeCell i)
  have hJ (i : Fin m) : ∃ q : ℤ,
      ⌊A x (J i) + 1 / 2⌋ = q * (m : ℤ) + (i.val : ℤ) :=
    Classical.choose_spec (changeCell i)
  have inj : Function.Injective J := by
    intro i k he
    obtain ⟨a, ha⟩ := hJ i
    obtain ⟨b, hb⟩ := hJ k
    rw [he] at ha
    exact cell_index i k a b (ha.symm.trans hb)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective J inj

/- Compactness gives uniform continuity in both directions. Rescale
   the target so that sharing one cell implies source distance below
   one, and nearby source points have target distance below one half. -/
private lemma cube_bound {m n : ℕ} (f : Coord m → Coord n) (g : Coord n → Coord m)
    (hf : ContinuousOn f (cubeSet m)) (hg : ContinuousOn g (f '' cubeSet m))
    (hinv : ∀ x ∈ cubeSet m, g (f x) = x) : m ≤ n := by
  by_cases hzero : m = 0
  · rw [hzero]
    exact Nat.zero_le _
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have K : IsCompact (cubeSet m) := isCompact_Icc
  have uf := K.uniformContinuousOn_of_continuous hf
  have ug := (K.image_of_continuousOn hf).uniformContinuousOn_of_continuous hg
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff.mp ug 1 zero_lt_one
  let s : ℝ := (δ / 2) / (m : ℝ)
  have hs : 0 < s := div_pos (half_pos hδ) hm
  have hprod : (m : ℝ) * s = δ / 2 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hm.ne'
  let A : Coord m → Coord n := fun x j => f x j / s
  have same (i : Fin m) (x y : Coord m) (hx : x ∈ cubeSet m) (hy : y ∈ cubeSet m)
      (hc : ∀ j, cell i (A x j) = cell i (A y j)) : dist x y < 1 := by
    have hdist : dist (f x) (f y) ≤ δ / 2 := by
      apply (dist_pi_le_iff (half_pos hδ).le).mpr
      intro j
      rw [Real.dist_eq]
      have hb := cell_close i (A x j) (A y j) (hc j)
      change |f x j / s - f y j / s| < (m : ℝ) at hb
      rw [← sub_div, abs_div, abs_of_pos hs] at hb
      have hb' := (div_lt_iff₀ hs).mp hb
      rw [hprod] at hb'
      exact hb'.le
    have hx' : f x ∈ f '' cubeSet m := ⟨x, hx, rfl⟩
    have hy' : f y ∈ f '' cubeSet m := ⟨y, hy, rfl⟩
    have hd : dist (f x) (f y) < δ := lt_of_le_of_lt hdist (half_lt_self hδ)
    have hh : dist (g (f x)) (g (f y)) < 1 := by
      apply hδg <;> assumption
    simpa only [hinv x hx, hinv y hy] using hh
  obtain ⟨ε, hε, hεf⟩ := Metric.uniformContinuousOn_iff.mp uf (s / 2) (half_pos hs)
  refine grid_bound A same ε hε ?_
  intro x hx y hy hd j
  have hd' : dist (f x) (f y) < s / 2 := by
    apply hεf <;> assumption
  have hcoord := lt_of_le_of_lt (coord_dist_le (f x) (f y) j) hd'
  rw [Real.dist_eq] at hcoord
  change |f x j / s - f y j / s| < (1 : ℝ) / 2
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_iff₀ hs]
  linarith only [hcoord]

/- Place a scaled translate of the unit cube inside the open source.
   The partial homeomorphism and its inverse induce the maps needed
   for the compact cube comparison. -/
private lemma chart_le {m n : ℕ} (e : OpenPartialHomeomorph (Coord m) (Coord n))
    (p : Coord m) (hp : p ∈ e.source) : m ≤ n := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds hp)
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  let d : Coord m → Coord m := fun x => r • x + p
  have hd : Continuous d := by
    have hc : Continuous (fun _ : Coord m => r) := continuous_const
    exact (hc.smul (continuous_id : Continuous (fun x : Coord m => x))).add
      (continuous_const : Continuous (fun _ : Coord m => p))
  have hmap : Set.MapsTo d (cubeSet m) e.source := by
    intro x hx
    apply hball
    rw [Metric.mem_ball]
    refine lt_of_le_of_lt ?_ (show r < ε from half_lt_self hε)
    apply (dist_pi_le_iff hr.le).mpr
    intro i
    have h0 : 0 ≤ x i := hx.1 i
    have h1 : x i ≤ 1 := hx.2 i
    change dist (r * x i + p i) (p i) ≤ r
    rw [Real.dist_eq, add_sub_cancel_right, abs_of_nonneg (mul_nonneg hr.le h0)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hr.le
  let f : Coord m → Coord n := fun x => e (d x)
  let g : Coord n → Coord m := fun y => r⁻¹ • (e.symm y - p)
  have hf : ContinuousOn f (cubeSet m) := e.continuousOn.comp hd.continuousOn hmap
  have hg0 : ContinuousOn g e.target := by
    have hc : ContinuousOn (fun _ : Coord n => r⁻¹) e.target := continuousOn_const
    have hc' : ContinuousOn (fun _ : Coord n => p) e.target := continuousOn_const
    exact hc.smul (e.symm.continuousOn.sub hc')
  have hg : ContinuousOn g (f '' cubeSet m) := by
    apply hg0.mono
    rintro y ⟨x, hx, rfl⟩
    exact e.map_source (hmap hx)
  refine cube_bound f g hf hg ?_
  intro x hx
  change r⁻¹ • (e.symm (e (d x)) - p) = x
  rw [e.left_inv (hmap hx)]
  change r⁻¹ • ((r • x + p) - p) = x
  rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/- Identify the two finite-dimensional coordinate models with real
   coordinate spaces. Partial composition intersects the chart domains
   with the inverse image of the target chart. The specified point proves
   nonemptiness. Applying the cube comparison in both directions gives
   equality of dimensions. The charts are explicit arguments so that the
   product chart can be assembled directly from its two factors. -/
private lemma rank_in_charts (E : Type*) (D : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {M : Type*} {P : Type*} [TopologicalSpace M] [TopologicalSpace P]
    (C : M ≃ₜ P) (p : M) (q : P) (hc : C p = q)
    (s : OpenPartialHomeomorph M E) (t : OpenPartialHomeomorph P D)
    (hsp : p ∈ s.source) (htq : q ∈ t.source) :
    Module.finrank ℝ E = Module.finrank ℝ D := by
  let a : E ≃ₜ Coord (Module.finrank ℝ E) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.toHomeomorph
  let b : D ≃ₜ Coord (Module.finrank ℝ D) :=
    (Module.finBasis ℝ D).equivFun.toContinuousLinearEquiv.toHomeomorph
  let A := s.trans a.toOpenPartialHomeomorph
  let B := t.trans b.toOpenPartialHomeomorph
  have hp : p ∈ A.source := ⟨hsp, Set.mem_univ _⟩
  have hq : q ∈ B.source := ⟨htq, Set.mem_univ _⟩
  let W := A.symm.trans (C.toOpenPartialHomeomorph.trans B)
  have hw : A p ∈ W.source := by
    refine ⟨A.map_source hp, ?_⟩
    change A.symm (A p) ∈ (C.toOpenPartialHomeomorph.trans B).source
    rw [A.left_inv hp]
    refine ⟨Set.mem_univ _, ?_⟩
    change C p ∈ B.source
    rwa [hc]
  exact le_antisymm (chart_le W (A p) hw)
    (chart_le W.symm (W (A p)) (W.map_source hw))

open Module

/-- Real tangent dimension in a topological product chart.
The open submanifolds carry restricted coordinate charts. We explicitly
form the product of the base and fiber charts at the corresponding points.
Mathlib realizes the tangent space of a boundaryless real manifold as a
copy of its model vector space, giving the coordinate identification of
the tangent dimensions. No differentiability of the homeomorphism is
required for this step of the proof of Lemma 6.31. -/
theorem realTangentDimensionInProductChart
    {EM : Type*} {EB : Type*} {EF : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
    {M : Type*} {B : Type*} {F : Type*}
    [TopologicalSpace M] [TopologicalSpace B] [TopologicalSpace F]
    [ChartedSpace EM M] [ChartedSpace EB B] [ChartedSpace EF F]
    [IsManifold 𝓘(ℝ, EM) ∞ M] [IsManifold 𝓘(ℝ, EB) ∞ B]
    [IsManifold 𝓘(ℝ, EF) ∞ F]
    (V : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens B)
    (C : V ≃ₜ (U × F)) (p : V) (b : U) (z : F) (hc : C p = (b, z)) :
    Module.finrank ℝ (TangentSpace 𝓘(ℝ, EM) (p : M)) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, EB) (b : B)) +
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, EF) z) := by
  let _ : Nonempty V := ⟨p⟩
  let _ : Nonempty U := ⟨b⟩
  let s : OpenPartialHomeomorph V EM := chartAt EM p
  let t : OpenPartialHomeomorph U EB := chartAt EB b
  let u : OpenPartialHomeomorph F EF := chartAt EF z
  have hsp : p ∈ s.source := mem_chart_source EM p
  have htb : b ∈ t.source := mem_chart_source EB b
  have huz : z ∈ u.source := mem_chart_source EF z
  have htu : (b, z) ∈ (t.prod u).source := ⟨htb, huz⟩
  have he : Module.finrank ℝ EM = Module.finrank ℝ (EB × EF) :=
    rank_in_charts EM (EB × EF) C p (b, z) hc s (t.prod u) hsp htu
  change Module.finrank ℝ EM = Module.finrank ℝ EB + Module.finrank ℝ EF
  simpa only [finrank_prod] using he

end

end NzLean.VariationNonabelianHodgeStructure
