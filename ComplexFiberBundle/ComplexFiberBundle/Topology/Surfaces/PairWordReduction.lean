import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Tauto

namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
open List
set_option maxHeartbeats 2400000

variable {α : Type*}

/-- A list of distinct oriented letters, closed under the pairing. -/
def PairedWord (rev : α → α) (w : List α) : Prop :=
  w.Nodup ∧ ∀ a ∈ w, rev a ∈ w

/-- Cuts retain the source and target boundary words. The last two sides
    are deliberately excluded from the cancellation rule. -/
inductive WordReduction (rev : α → α) : List α → List α → Prop
  | refl (w) : WordReduction rev w w
  | trans {u v w} : WordReduction rev u v → WordReduction rev v w → WordReduction rev u w
  | cycle (X Y) : WordReduction rev (X ++ Y) (Y ++ X)
  | slide (a : α) (B C D E : List α) : WordReduction rev
      ([a] ++ B ++ C ++ [rev a] ++ D ++ E)
      ([a] ++ C ++ B ++ [rev a] ++ E ++ D)
  | cancel (a : α) (X : List α) (hne : X ≠ []) :
      WordReduction rev ([a,rev a] ++ X) X

variable {rev : α → α} {w u : List α}

private theorem perm_paired (p : w.Perm u) (h : PairedWord rev w) : PairedWord rev u :=
  ⟨p.nodup_iff.mp h.1,fun a ha => p.mem_iff.mp (h.2 a (p.mem_iff.mpr ha))⟩

theorem WordReduction.preserves (hi : Function.Involutive rev) (r : WordReduction rev w u)
    (h : PairedWord rev w) : PairedWord rev u := by
  induction r with
  | refl => exact h
  | trans _ _ ih jh => exact jh (ih h)
  | cycle X Y => exact perm_paired perm_append_comm h
  | slide a B C D E =>
    apply perm_paired _ h
    simpa only [append_assoc] using
      (((perm_append_comm (l₁ := B) (l₂ := C)).append_left [a]).append
        (perm_append_comm (l₁ := D) (l₂ := E) |>.append_left [rev a]))
  | cancel a X _ =>
    have hv := nodup_append'.mp h.1
    refine ⟨hv.2.1,?_⟩
    intro b hb
    have ht := h.2 b (mem_append.mpr (.inr hb))
    rcases mem_append.mp ht with ht | ht
    · have hbb : b ∈ [a,rev a] := by
        simp only [mem_cons,not_mem_nil,or_false] at ht ⊢
        rcases ht with he | he
        · exact .inr ((hi b).symm.trans (congrArg rev he))
        · exact .inl (hi.injective he)
      exact False.elim (hv.2.2 hbb hb)
    · exact ht

theorem WordReduction.nonempty (r : WordReduction rev w u) (hne : w ≠ []) : u ≠ [] := by
  induction r with
  | refl => exact hne
  | trans _ _ ih jh => exact jh (ih hne)
  | cycle X Y => simpa [and_comm] using hne
  | slide => simp
  | cancel _ _ h => exact h

private theorem has_pair (hi : Function.Involutive rev) (hf : ∀ a, rev a ≠ a)
    {a : α} (ha : a ∈ w) (hb : rev a ∈ w) :
    ∃ (b : α) (P X Q : List α), w = P ++ [b] ++ X ++ [rev b] ++ Q := by
  obtain ⟨P,Q,rfl⟩ := append_of_mem ha
  simp only [mem_append,mem_cons] at hb
  rcases hb with h | h | h
  · obtain ⟨U,V,rfl⟩ := append_of_mem h
    exact ⟨rev a,U,V,Q,by simp [hi a]⟩
  · exact (hf a h).elim
  · obtain ⟨U,V,rfl⟩ := append_of_mem h
    exact ⟨a,P,U,V,by simp⟩

private theorem shortest_pair (hi : Function.Involutive rev) (hf : ∀ a, rev a ≠ a)
    (h : PairedWord rev w) (hne : w ≠ []) :
    ∃ (a : α) (P X Q : List α), w = P ++ [a] ++ X ++ [rev a] ++ Q ∧
      ∀ b ∈ X, rev b ∉ X := by
  classical
  let p (n : ℕ) : Prop := ∃ (a : α) (P X Q : List α),
    w = P ++ [a] ++ X ++ [rev a] ++ Q ∧ X.length = n
  obtain ⟨a,ha⟩ := exists_mem_of_ne_nil _ hne
  obtain ⟨a,P,X,Q,hh⟩ := has_pair hi hf ha (h.2 a ha)
  have hp : ∃ n, p n := ⟨_,a,P,X,Q,hh,rfl⟩
  obtain ⟨b,L,M,N,e,hlen⟩ := Nat.find_spec hp
  refine ⟨b,L,M,N,e,?_⟩
  intro c hc hc'
  obtain ⟨d,A,B,C,he⟩ := has_pair hi hf hc hc'
  have hle := Nat.find_min' hp (m := B.length) (show p B.length from
    ⟨d,L ++ [b] ++ A,B,C ++ [rev b] ++ N,by rw [e,he]; simp,rfl⟩)
  rw [he] at hlen
  simp only [length_append,length_cons,length_nil] at hlen
  omega

private theorem alternative (hi : Function.Involutive rev) (hf : ∀ a, rev a ≠ a)
    (h : PairedWord rev w) (hne : w ≠ []) :
    (∃ (a : α) (P Q : List α), w = P ++ [a,rev a] ++ Q) ∨
    ∃ (a b : α) (P X Y Z Q : List α),
      w = P ++ [a] ++ X ++ [b] ++ Y ++ [rev a] ++ Z ++ [rev b] ++ Q := by
  obtain ⟨a,P,X,Q,rfl,hx⟩ := shortest_pair hi hf h hne
  cases X with
  | nil => exact .inl ⟨a,P,Q,by simp⟩
  | cons b U =>
    right
    have hb := h.2 b (by simp)
    have hn := h.1
    rw [show P ++ [a] ++ (b :: U) ++ [rev a] ++ Q =
        P ++ a :: b :: (U ++ rev a :: Q) by simp] at hn
    have hu := (nodup_append'.mp hn).2.1
    have hba : b ≠ a := fun e => (nodup_cons.mp hu).1 (by simp [e])
    have hbb : rev b ≠ a := by
      intro e
      have EQ : rev a = b := by rw [← e,hi b]
      exact (nodup_cons.mp (nodup_cons.mp hu).2).1 (by simp [EQ])
    have he : rev b ∉ b :: U := hx b (by simp)
    simp only [mem_append,mem_singleton] at hb
    rcases hb with (((hP|hA)|hU)|hB)|hQ
    · obtain ⟨R,S,rfl⟩ := append_of_mem hP
      exact ⟨rev b,a,R,S,[],U,Q,by simp [hi b]⟩
    · exact (hbb hA).elim
    · exact (he hU).elim
    · exact (hba (hi.injective hB)).elim
    · obtain ⟨R,S,rfl⟩ := append_of_mem hQ
      exact ⟨a,b,P,[],U,R,S,by simp⟩

/-- Pull out the crossing pairs a,b. Each slide rotates the two gaps of
    the chosen pair independently. The cut between Q and P is restored
    before the four extracted sides, so any completed suffix stays intact. -/
theorem WordReduction.extract (rev : α → α) (a b : α) (P X Y Z Q : List α) :
    WordReduction rev (P ++ [a] ++ X ++ [b] ++ Y ++ [rev a] ++ Z ++ [rev b] ++ Q)
      (P ++ Z ++ Y ++ X ++ Q ++ [a,b,rev a,rev b]) := by
  have s₀ := cycle (rev := rev) P ([a] ++ X ++ [b] ++ Y ++ [rev a] ++ Z ++ [rev b] ++ Q)
  have s₁ := slide (rev := rev) a X ([b] ++ Y) (Z ++ [rev b] ++ Q) P
  have s₂ := cycle (rev := rev) [a] ([b] ++ Y ++ X ++ [rev a] ++ P ++ Z ++ [rev b] ++ Q)
  have s₃ := slide (rev := rev) b (Y ++ X) ([rev a] ++ P ++ Z) Q [a]
  have s₄ := cycle (rev := rev) ([b,rev a] ++ P ++ Z ++ Y ++ X ++ [rev b]) ([a] ++ Q)
  have s₅ := slide (rev := rev) a Q [b] (P ++ Z ++ Y ++ X) [rev b]
  have s₆ := cycle (rev := rev) [a] ([b] ++ Q ++ [rev a,rev b] ++ P ++ Z ++ Y ++ X)
  have s₇ := slide (rev := rev) b Q [rev a] [] (P ++ Z ++ Y ++ X ++ [a])
  have s₈ := cycle (rev := rev) ([b,rev a] ++ Q ++ [rev b] ++ P ++ Z ++ Y ++ X) [a]
  have s₉ := slide (rev := rev) a [b] [] Q ([rev b] ++ P ++ Z ++ Y ++ X)
  have s₁₀ := cycle (rev := rev) [a,b,rev a,rev b] (P ++ Z ++ Y ++ X ++ Q)
  simp only [append_assoc,cons_append,nil_append,append_nil]
    at s₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ ⊢
  exact (((((((((s₀.trans s₁).trans s₂).trans s₃).trans s₄).trans s₅).trans
    s₆).trans s₇).trans s₈).trans s₉).trans s₁₀

private theorem strip_adjacent (rev : α → α) (a : α) (P Q : List α)
    (hne : P ++ Q ≠ []) : WordReduction rev (P ++ [a,rev a] ++ Q) (P ++ Q) := by
  have h₁ := WordReduction.cycle (rev := rev) P ([a,rev a] ++ Q)
  have h₂ := WordReduction.cancel (rev := rev) a (Q ++ P) (by simpa [and_comm] using hne)
  have h₃ := WordReduction.cycle (rev := rev) Q P
  simp only [append_assoc,cons_append,nil_append] at h₁ h₂ ⊢
  exact (h₁.trans h₂).trans h₃

private def handles (rev : α → α) (l : List (α × α)) :=
  l.flatMap (fun p => [p.1,p.2,rev p.1,rev p.2])

private theorem unfinished_part (hi : Function.Involutive rev)
    {l : List (α × α)} (h : PairedWord rev (w ++ handles rev l)) :
    PairedWord rev w := by
  have hd := nodup_append'.mp h.1
  refine ⟨hd.1,?_⟩
  intro a ha
  rcases mem_append.mp (h.2 a (mem_append.mpr (.inl ha))) with ht|ht
  · exact ht
  · exfalso
    apply hd.2.2 ha
    obtain ⟨⟨b,c⟩,hp,hbc⟩ := mem_flatMap.mp ht
    refine mem_flatMap.mpr ⟨(b,c),hp,?_⟩
    simp only [mem_cons,not_mem_nil,or_false] at hbc ⊢
    rcases hbc with h|h|h|h
    · exact .inr (.inr (.inl ((hi a).symm.trans (congrArg rev h))))
    · exact .inr (.inr (.inr ((hi a).symm.trans (congrArg rev h))))
    · exact .inl (hi.injective h)
    · exact .inr (.inl (hi.injective h))

private def NormalWord (rev : α → α) (u : List α) : Prop :=
  (∃ a, u = [a,rev a]) ∨ ∃ blocks : List (α × α), u = handles rev blocks

private theorem finish_handles (hi : Function.Involutive rev) (hf : ∀ a, rev a ≠ a)
    (n : ℕ) (w : List α) (l : List (α × α)) (hn : w.length ≤ n)
    (h : PairedWord rev (w ++ handles rev l)) (hne : w ++ handles rev l ≠ []) :
    ∃ u, WordReduction rev (w ++ handles rev l) u ∧ NormalWord rev u := by
  induction n generalizing w l with
  | zero =>
    have hw : w = [] := length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    subst w
    exact ⟨_,.refl _,.inr ⟨l,rfl⟩⟩
  | succ n ih =>
    by_cases hw : w = []
    · subst w
      exact ⟨_,.refl _,.inr ⟨l,rfl⟩⟩
    rcases alternative hi hf (unfinished_part hi h) hw with
      ⟨a,P,Q,rfl⟩ | ⟨a,b,P,X,Y,Z,Q,rfl⟩
    · by_cases ht : P ++ Q ++ handles rev l = []
      · obtain ⟨⟨rfl,rfl⟩,he⟩ := append_eq_nil_iff.mp ht |>.imp_left append_eq_nil_iff.mp
        exact ⟨_,.refl _,.inl ⟨a,by simp [he]⟩⟩
      · have hs : WordReduction rev (P ++ [a,rev a] ++ Q ++ handles rev l)
            (P ++ Q ++ handles rev l) := by
          simpa only [append_assoc] using strip_adjacent rev a P (Q ++ handles rev l)
            (by simpa only [append_assoc] using ht)
        have hl : (P ++ Q).length ≤ n := by
          simp only [length_append,length_cons,length_nil] at hn ⊢
          omega
        obtain ⟨u,hr,hu⟩ := ih (P ++ Q) l hl (hs.preserves hi h) ht
        exact ⟨u,hs.trans hr,hu⟩
    · have hs : WordReduction rev
          (P ++ [a] ++ X ++ [b] ++ Y ++ [rev a] ++ Z ++ [rev b] ++ Q ++ handles rev l)
          (P ++ Z ++ Y ++ X ++ Q ++ handles rev (l ++ [(a,b)])) := by
        simpa only [handles,flatMap_append,flatMap_cons,flatMap_nil,append_nil,append_assoc]
          using WordReduction.extract rev a b P X Y Z (Q ++ handles rev l)
      have hl : (P ++ Z ++ Y ++ X ++ Q).length ≤ n := by
        simp only [length_append,length_cons,length_nil] at hn ⊢
        omega
      obtain ⟨u,hr,hu⟩ := ih _ _ hl (hs.preserves hi h) (hs.nonempty hne)
      exact ⟨u,hs.trans hr,hu⟩

/-- An oriented paired boundary reduces to one inverse digon or to a nonempty
    product of commutator blocks, without introducing or duplicating letters. -/
theorem pairedWord_reduction (hi : Function.Involutive rev) (hf : ∀ a, rev a ≠ a)
    (h : PairedWord rev w) (hne : w ≠ []) :
    ∃ u, WordReduction rev w u ∧ PairedWord rev u ∧ u ≠ [] ∧
      ((∃ a, u = [a,rev a]) ∨ ∃ blocks : List (α × α),
        u = blocks.flatMap (fun p => [p.1,p.2,rev p.1,rev p.2])) := by
  have hh := finish_handles hi hf w.length w [] le_rfl
  simp only [handles,flatMap_nil,append_nil] at hh
  obtain ⟨u,hr,hu⟩ := hh h hne
  exact ⟨u,hr,hr.preserves hi h,hr.nonempty hne,hu⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
