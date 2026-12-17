import ComplexFiberBundle.Topology.Surfaces.RegularDiskFrame
import ComplexFiberBundle.Topology.Surfaces.DiskSideCancellation

noncomputable section
open Set Metric
open scoped unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000

variable {α : Type*} {a : α → I → RoundDisk} {i j : α} {w : List α}

private theorem chain_successor {x y : RoundDisk} {k : α} (h : Links a w x y) (hk : k ∈ w) :
    a k 1 = y ∨ ∃ l ∈ w, a k 1 = a l 0 := by
  induction w generalizing x with
  | nil => simp at hk
  | cons m w ih =>
    rw [Links] at h
    rcases List.mem_cons.mp hk with rfl|hm
    · cases w with
      | nil => exact .inl h.2
      | cons n w =>
        rw [Links] at h
        exact .inr ⟨n,by simp,h.2.1⟩
    · rcases ih h.2 hm with h'|⟨l,hl,h'⟩
      · exact .inl h'
      · exact .inr ⟨l,List.mem_cons_of_mem _ hl,h'⟩

private theorem chain_last {x y : RoundDisk} (h : Links a w x y) (hne : w ≠ []) :
    ∃ l ∈ w, a l 1 = y := by
  induction w generalizing x with
  | nil => exact (hne rfl).elim
  | cons m w ih =>
    rw [Links] at h
    by_cases e : w = []
    · subst w
      exact ⟨m,by simp,h.2⟩
    obtain ⟨l,hl,h'⟩ := ih h.2 e
    exact ⟨l,List.mem_cons_of_mem _ hl,h'⟩

private theorem chain_apply {x y : RoundDisk} (h : Links a w x y) (q : RoundDisk → RoundDisk) :
    Links (fun i t => q (a i t)) w (q x) (q y) := by
  induction w generalizing x with
  | nil => exact congrArg q (show x = y from h)
  | cons k w ih =>
    rw [Links] at h ⊢
    exact ⟨congrArg q h.1,ih h.2⟩

private theorem Frame.endpoints (h : Frame w a) {i j : α} (hi : i ∈ w)
    (hj : j ∈ w) (hne : i ≠ j) {s t : I} (he : a i s = a j t) : s = 0 ∨ s = 1 := by
  rcases s.property.1.eq_or_lt with H|H
  · exact .inl (Subtype.ext H.symm)
  rcases s.property.2.eq_or_lt with G|G
  · exact .inr (Subtype.ext G)
  exact (hne (h.separate i hi j hj s t ⟨H,G⟩ he)).elim

theorem Frame.cancel
    (h : Frame (i::j::w) a) (hn : (i::j::w).Nodup) (hl : 2 ≤ w.length) :
    ∃ q : RoundDisk → RoundDisk, Continuous q ∧ Function.Surjective q ∧
      (∀ x y, q x = q y ↔ x = y ∨ (∃ s, x = a i s ∧ y = a j (σ s)) ∨
        (∃ s, y = a i s ∧ x = a j (σ s))) ∧ Frame w (fun k t => q (a k t)) := by
  cases w with
  | nil => simp at hl
  | cons f w =>
  cases w with
  | nil => simp at hl
  | cons g w =>
  let T := f :: g :: w
  let W := i :: j :: T
  have hi : i ∈ W := by simp [W]
  have hj : j ∈ W := by simp [W]
  have hf : f ∈ W := by simp [W,T]
  have hg : g ∈ W := by simp [W,T]
  have incl : T ⊆ W := fun _ hk => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk)
  have hni : i ∉ j :: T := (List.nodup_cons.mp hn).1
  have hnj : j ∉ T := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
  have hnf : f ∉ g :: w := (List.nodup_cons.mp
    (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2).1
  have nij : i ≠ j := fun e => hni (by simp [e])
  have nfi : f ≠ i := fun e => hni (by simp [T,e.symm])
  have ngi : g ≠ i := fun e => hni (by simp [T,e.symm])
  obtain ⟨x,hx⟩ := h.closes
  rw [Links,Links] at hx
  have hij := hx.2.1
  have hc : Links a T (a j 1) (a i 0) := hx.1 ▸ hx.2.2
  have hjf : a j 1 = a f 0 := hc.1
  have hfg : a f 1 = a g 0 := hc.2.1
  have hm (s t : I) (he : a i s = a j t) : s = 1 ∧ t = 0 := by
    rcases h.endpoints hi hj nij he with rfl|rfl
    · rcases h.endpoints hj hi nij.symm he.symm with rfl|rfl
      · exact (nij (h.starts _ hi _ hj he)).elim
      · exact (nfi (h.starts _ hf _ hi (hjf.symm.trans he.symm))).elim
    exact ⟨rfl,h.injective j hj (he.symm.trans hij)⟩
  have ends (k) (hk : k ∈ T) : a k 1 ≠ a j 0 ∧ a k 1 ≠ a f 0 := by
    have hh : a k 1 = a i 0 ∨ ∃ l ∈ g :: w, a k 1 = a l 0 := by
      rcases List.mem_cons.mp hk with rfl|e
      · exact .inr ⟨g,by simp,hfg⟩
      · exact chain_successor (w := g :: w) (x := a f 1) hc.2 e
    rcases hh with e|⟨l,hl',e⟩
    · exact ⟨fun eq => nij (h.starts _ hi _ hj (e.symm.trans eq)),
        fun eq => nfi (h.starts _ hf _ hi (eq.symm.trans e))⟩
    have hm' : l ∈ T := List.mem_cons_of_mem f hl'
    constructor
    · intro eq
      exact hnj ((h.starts _ hj _ (incl hm') (eq.symm.trans e)).symm ▸ hm')
    · intro eq
      exact hnf ((h.starts _ hf _ (incl hm') (eq.symm.trans e)).symm ▸ hl')
  have left (k) (hk : k ∈ T) (s t) (he : a i s = a k t) :
      s = 0 ∧ t = 1 ∧ k ≠ f := by
    have hn' : i ≠ k := fun e => hni (List.mem_cons_of_mem _ (e.symm ▸ hk))
    rcases h.endpoints (incl hk) hi hn'.symm he.symm with rfl|rfl
    · rcases h.endpoints hi (incl hk) hn' he with rfl|rfl
      · exact (hn' (h.starts _ hi _ (incl hk) he)).elim
      · have eq := h.starts _ hj _ (incl hk) (hij.symm.trans he)
        exact (hnj (eq.symm ▸ hk)).elim
    rcases h.endpoints hi (incl hk) hn' he with rfl|rfl
    · refine ⟨rfl,rfl,?_⟩
      intro e
      rw [e,hfg] at he
      exact ngi (h.starts _ hg _ hi he.symm)
    · exact ((ends k hk).1 (he.symm.trans hij)).elim
  have right (k) (hk : k ∈ T) (s t) (he : a j s = a k t) :
      s = 1 ∧ t = 0 ∧ k = f := by
    have hn' : j ≠ k := fun e => hnj (e.symm ▸ hk)
    rcases h.endpoints hj (incl hk) hn' he with rfl|rfl
    · rcases h.endpoints (incl hk) hj hn'.symm he.symm with rfl|rfl
      · exact (hn' (h.starts _ hj _ (incl hk) he)).elim
      · exact ((ends k hk).1 he.symm).elim
    rcases h.endpoints (incl hk) hj hn'.symm he.symm with rfl|rfl
    · exact ⟨rfl,rfl,h.starts _ (incl hk) _ hf (he.symm.trans hjf)⟩
    · exact ((ends k hk).2 (he.symm.trans hjf)).elim
  obtain ⟨q,hq,sur,eq,bnd⟩ := collapse_pair (a i) (a j) (h.continuous _ hi)
    (h.continuous _ hj) (h.injective _ hi) (h.injective _ hj)
    (h.on_circle _ hi) (h.on_circle _ hj) hij hm
  have hq0 : q (a i 0) = q (a j 1) :=
    (eq _ _).mpr (.inr (.inl ⟨0,rfl,by rw [unitInterval.symm_zero]⟩))
  refine ⟨q,hq,sur,eq,fun k hk => hq.comp (h.continuous _ (incl hk)),?_,?_,?_,?_,?_,?_⟩
  · intro k hk s t he
    rcases (eq _ _).mp he with ee|⟨r,hs,ht⟩|⟨r,ht,hs⟩
    · exact h.injective k (incl hk) ee
    · exact ((left k hk _ _ hs.symm).2.2 (right k hk _ _ ht.symm).2.2).elim
    · exact ((left k hk _ _ ht.symm).2.2 (right k hk _ _ hs.symm).2.2).elim
  · intro k hk t
    exact (bnd _).mpr ⟨h.on_circle k (incl hk) t,fun s hs => (left k hk s t hs).1,
      fun s hs => (right k hk s t hs).1⟩
  · intro z hz
    obtain ⟨y,rfl⟩ := sur z
    obtain ⟨hy,h1,h2⟩ := (bnd y).mp hz
    obtain ⟨k,hk,t,rfl⟩ := h.cover _ hy
    rcases List.mem_cons.mp hk with rfl|hk
    · rw [h1 _ rfl,hq0,hjf]
      exact ⟨f,by simp,0,rfl⟩
    rcases List.mem_cons.mp hk with rfl|hk
    · rw [h2 _ rfl,hjf]
      exact ⟨f,by simp,0,rfl⟩
    exact ⟨k,hk,t,rfl⟩
  · intro k hk l hl' s t hs he
    rcases (eq _ _).mp he with ee|⟨r,hk',_⟩|⟨r,_,hk'⟩
    · exact h.separate k (incl hk) l (incl hl') s t hs ee
    · rw [(left k hk _ _ hk'.symm).2.1] at hs
      exact (lt_irrefl _ hs.2).elim
    · rw [(right k hk _ _ hk'.symm).2.1] at hs
      exact (lt_irrefl _ hs.1).elim
  · intro k hk l hl' he
    rcases (eq _ _).mp he with ee|⟨r,hk',_⟩|⟨r,hl'',_⟩
    · exact h.starts k (incl hk) l (incl hl') ee
    · exact (zero_ne_one (left k hk _ _ hk'.symm).2.1).elim
    · exact (zero_ne_one (left l hl' _ _ hl''.symm).2.1).elim
  · exact ⟨q (a j 1),hq0 ▸ chain_apply hc q⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
