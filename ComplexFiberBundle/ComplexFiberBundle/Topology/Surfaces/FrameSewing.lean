import ComplexFiberBundle.Topology.Surfaces.FrameReparametrization

noncomputable section
open Set Metric Filter
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {α : Type*} {a b : α → I → RoundDisk}
  {w u v : List α} {x y : RoundDisk} {i j : α}

/-- A closed disk cut into two disks along a common arc. The two lists
give the arcs left on the outside. The selected arcs point in opposite
directions along the seam. -/
structure CutDisk (i j : α) (u v : List α) (a b c : α → I → RoundDisk)
    (l r : RoundDisk → RoundDisk) : Prop where
  frame : Frame (u ++ v) c
  lc : Continuous l
  rc : Continuous r
  li : Function.Injective l
  ri : Function.Injective r
  cover : ∀ z, z ∈ range l ∨ z ∈ range r
  seam : ∀ x y, l x = r y ↔ ∃ t : I, x = a i t ∧ y = b j (σ t)
  left : ∀ k ∈ u, ∀ t, c k t = l (a k t)
  right : ∀ k ∈ v, ∀ t, c k t = r (b k t)

namespace Frame
lemma old_hits_seam (h : Frame (i :: u) a) (hu : i ∉ u) {k : α} (hk : k ∈ u)
    {s t : I} (he : a i t = a k s) : t = 0 ∨ t = 1 :=
  h.endpoint (List.mem_cons_self) (List.mem_cons_of_mem _ hk)
    (fun eq => hu (eq ▸ hk)) he

lemma other_start (h : Frame (i :: u) a) (hu : i ∉ u) {k : α} (hk : k ∈ u)
    {t : I} (he : a i t = a k 0) : t = 1 := by
  rcases h.old_hits_seam hu hk he with ht|ht
  · subst t
    exact (hu ((h.starts i List.mem_cons_self _ (List.mem_cons_of_mem _ hk) he).symm ▸ hk)).elim
  exact ht

lemma other_open (h : Frame (i :: u) a) (hu : i ∉ u) {k : α} (hk : k ∈ u)
    {s t : I} (hs : s.val ∈ Ioo (0:ℝ) 1) : a k s ≠ a i t :=
  fun he => hu (h.separate k (List.mem_cons_of_mem _ hk) i List.mem_cons_self s t hs he ▸ hk)

lemma end_links (h : Frame (i :: u) a) : Links a u (a i 1) (a i 0) := by
  obtain ⟨x,hx⟩ := h.closes
  rw [Links] at hx
  exact hx.1 ▸ hx.2

lemma seam_end (h : Frame (i :: u) a) {z : RoundDisk}
    (hz : z.val ∈ sphere (0:ℂ) 1) (ho : ∀ t : I, t.val ∈ Ioo (0:ℝ) 1 → a i t ≠ z) :
    ∃ k ∈ u, ∃ t, a k t = z := by
  obtain ⟨k,hk,t,rfl⟩ := h.cover z hz
  rcases List.mem_cons.mp hk with eq|hk
  · subst k
    have hends : t = 0 ∨ t = 1 := by
      rcases t.property.1.eq_or_lt with e|e
      · exact Or.inl (Subtype.ext e.symm)
      rcases t.property.2.eq_or_lt with e'|e'
      · exact Or.inr (Subtype.ext e')
      exact (ho t ⟨e,e'⟩ rfl).elim
    have aux : ∀ {w : List α} {x y : RoundDisk}, Links a w x y →
        x ≠ y → (∃ k ∈ w, ∃ t, a k t = x) ∧ (∃ k ∈ w, ∃ t, a k t = y) := by
      intro w x y hw hn
      induction w generalizing x with
      | nil => exact (hn hw).elim
      | cons k w ih =>
        rw [Links] at hw
        refine ⟨⟨k,by simp,0,hw.1.symm⟩,?_⟩
        by_cases e : a k 1 = y
        · exact ⟨k,by simp,1,e⟩
        obtain ⟨l,hl,he⟩ := (ih hw.2 e).2
        exact ⟨l,List.mem_cons_of_mem _ hl,he⟩
    have hn : a i 1 ≠ a i 0 :=
      fun e => one_ne_zero (h.injective _ List.mem_cons_self e)
    have he := aux h.end_links hn
    rcases hends with rfl|rfl
    · exact he.2
    · exact he.1
  exact ⟨k,hk,t,rfl⟩

end Frame

variable {c : α → I → RoundDisk} {l r : RoundDisk → RoundDisk}

structure JoinedSides (i : α) (u : List α) (a c : α → I → RoundDisk)
    (l : RoundDisk → RoundDisk) : Prop where
  frame : Frame (i :: u) a
  fresh : i ∉ u
  inj : Function.Injective l
  cont : Continuous l
  compat : ∀ k ∈ u, ∀ t, c k t = l (a k t)
  outer : ∀ p, (l p).val ∈ sphere (0:ℂ) 1 ↔ p.val ∈ sphere (0:ℂ) 1 ∧
    ∀ t : I, t.val ∈ Ioo (0:ℝ) 1 → a i t ≠ p

namespace JoinedSides

variable (h : JoinedSides i u a c l)
include h

lemma cont_side {k : α} (hk : k ∈ u) : Continuous (c k) := by
  rw [show c k = l ∘ a k from funext (h.compat k hk)]
  exact h.cont.comp (h.frame.continuous k (List.mem_cons_of_mem _ hk))

lemma inj_side {k : α} (hk : k ∈ u) : Function.Injective (c k) := by
  rw [show c k = l ∘ a k from funext (h.compat k hk)]
  exact h.inj.comp (h.frame.injective k (List.mem_cons_of_mem _ hk))

lemma on_circle {k : α} (hk : k ∈ u) (s : I) : (c k s).val ∈ sphere (0:ℂ) 1 := by
  rw [h.compat k hk]
  refine (h.outer _).mpr ⟨h.frame.on_circle k (List.mem_cons_of_mem _ hk) s,?_⟩
  intro t ht e
  rcases h.frame.old_hits_seam h.fresh hk e with e'|e'
  · exact ht.1.ne (congrArg Subtype.val e'.symm)
  · exact ht.2.ne (congrArg Subtype.val e')

lemma covers {z : RoundDisk} (hz : z.val ∈ sphere (0:ℂ) 1) (hl : z ∈ range l) :
    ∃ k ∈ u, ∃ t, c k t = z := by
  obtain ⟨x,rfl⟩ := hl
  obtain ⟨ha,hb⟩ := (h.outer _).mp hz
  obtain ⟨k,hk,t,ht⟩ := h.frame.seam_end ha hb
  exact ⟨k,hk,t,(h.compat k hk t).trans (congrArg l ht)⟩

lemma sep {k m : α} (hk : k ∈ u) (hm : m ∈ u) {s t : I}
    (hs : s.val ∈ Ioo (0:ℝ) 1) (he : c k s = c m t) : k = m := by
  rw [h.compat k hk,h.compat m hm] at he
  exact h.frame.separate _ (List.mem_cons_of_mem _ hk) _ (List.mem_cons_of_mem _ hm)
    _ _ hs (h.inj he)

lemma starts {k m : α} (hk : k ∈ u) (hm : m ∈ u) (he : c k 0 = c m 0) : k = m := by
  rw [h.compat k hk,h.compat m hm] at he
  exact h.frame.starts _ (List.mem_cons_of_mem _ hk) _ (List.mem_cons_of_mem _ hm) (h.inj he)

lemma links : Links c u (l (a i 1)) (l (a i 0)) :=
  h.frame.end_links.post l h.compat

end JoinedSides

theorem make_cutDisk (ha : Frame (i :: u) a) (hb : Frame (j :: v) b)
    (hu : i ∉ u) (hv : j ∉ v) (hd : List.Disjoint u v) :
    ∃ (c : α → I → RoundDisk) (l r : RoundDisk → RoundDisk), CutDisk i j u v a b c l r := by
  classical
  obtain ⟨l,r,hl,hr,li,ri,co,hseam,ho,hp⟩ :=
    sewDiskArcs (a i) (b j ∘ σ) (ha.continuous i List.mem_cons_self)
      ((hb.continuous j List.mem_cons_self).comp unitInterval.continuous_symm)
      (ha.injective i List.mem_cons_self)
      ((hb.injective j List.mem_cons_self).comp unitInterval.symm_bijective.injective)
      (ha.on_circle i List.mem_cons_self) (fun t => hb.on_circle j List.mem_cons_self (σ t))
  let c : α → I → RoundDisk := fun k t =>
    if k ∈ u then l (a k t) else r (b k t)
  have h₁ : JoinedSides i u a c l :=
    ⟨ha,hu,li,hl,fun _ h _ => ite_eq_left h,ho⟩
  have h₂ : JoinedSides j v b c r := by
    refine ⟨hb,hv,ri,hr,fun k h _ => ite_eq_right (show k ∉ u from fun h' => hd h' h),?_⟩
    intro x
    rw [hp]
    apply and_congr_right
    intro _
    constructor
    · intro h t ht
      have e := h (σ t) (show (σ t).val ∈ Ioo (0:ℝ) 1 by
        change 1 - t.val ∈ Ioo (0:ℝ) 1
        exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩)
      simpa using e
    · intro h t ht
      exact h (σ t) (by
        change 1 - t.val ∈ Ioo (0:ℝ) 1
        exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩)
  have hs (x y : RoundDisk) : l x = r y ↔ ∃ t, x = a i t ∧ y = b j (σ t) := by
    rw [hseam]
    exact exists_congr fun t => and_congr eq_comm eq_comm
  have hu₁ : l (a i 1) = r (b j 0) := (hs _ _).mpr ⟨1,rfl,by simp⟩
  have hu₀ : l (a i 0) = r (b j 1) := (hs _ _).mpr ⟨0,rfl,by simp⟩
  have separate {k m : α} (hk : k ∈ u) (hm : m ∈ v) {s t : I}
      (e : c k s = c m t) : ∃ t' : I, a k s = a i t' ∧ b m t = b j (σ t') := by
    rw [h₁.compat k hk,h₂.compat m hm] at e
    exact (hs _ _).mp e
  have hd' {k m : α} (hk : k ∈ u) (hm : m ∈ v) : c k 0 ≠ c m 0 := by
    intro e
    obtain ⟨t,ht,ht'⟩ := separate hk hm e
    have ht₁ := ha.other_start hu hk ht.symm
    have ht₂ := hb.other_start hv hm ht'.symm
    simp [ht₁] at ht₂
  have H : Frame (u ++ v) c := by
    refine ⟨fun k hk => (List.mem_append.mp hk).elim (fun e => h₁.cont_side e)
        (fun e => h₂.cont_side e),
      fun k hk => (List.mem_append.mp hk).elim (fun e => h₁.inj_side e)
        (fun e => h₂.inj_side e),
      fun k hk => (List.mem_append.mp hk).elim (fun e => h₁.on_circle e)
        (fun e => h₂.on_circle e),?_,?_,?_,?_⟩
    · intro z hz
      rcases co z with h|h
      · obtain ⟨k,hk,ht⟩ := h₁.covers hz h
        exact ⟨k,List.mem_append.mpr (Or.inl hk),ht⟩
      · obtain ⟨k,hk,ht⟩ := h₂.covers hz h
        exact ⟨k,List.mem_append.mpr (Or.inr hk),ht⟩
    · intro k hk m hm s t ht e
      rcases List.mem_append.mp hk with hk|hk <;> rcases List.mem_append.mp hm with hm|hm
      · exact h₁.sep hk hm ht e
      · obtain ⟨_,h,_⟩ := separate hk hm e
        exact (ha.other_open hu hk ht h).elim
      · obtain ⟨_,_,h⟩ := separate hm hk e.symm
        exact (hb.other_open hv hk ht h).elim
      · exact h₂.sep hk hm ht e
    · intro k hk m hm e
      rcases List.mem_append.mp hk with hk|hk <;> rcases List.mem_append.mp hm with hm|hm
      · exact h₁.starts hk hm e
      · exact (hd' hk hm e).elim
      · exact (hd' hm hk e.symm).elim
      · exact h₂.starts hk hm e
    · have h := h₁.links
      rw [hu₀,hu₁] at h
      exact ⟨_,h.append h₂.links⟩
  exact ⟨c,l,r,H,hl,hr,li,ri,co,hs,h₁.compat,h₂.compat⟩

namespace CutDisk

def joint (l r : RoundDisk → RoundDisk) : RoundDisk ⊕ RoundDisk → RoundDisk := Sum.elim l r

variable (D : CutDisk i j u v a b c l r)
include D

lemma joint_surj : Function.Surjective (joint l r) := by
  intro z
  rcases D.cover z with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact ⟨.inl x,rfl⟩
  · exact ⟨.inr x,rfl⟩

lemma factors {Y : Type*} {p q : RoundDisk → Y}
    (he : ∀ t, p (a i t) = q (b j (σ t))) :
    ∃ k : RoundDisk → Y, (∀ x, k (l x) = p x) ∧ (∀ y, k (r y) = q y) := by
  let h := Sum.elim p q
  have hf : ∀ x y, joint l r x = joint l r y → h x = h y := by
    rintro (x|x) (y|y) e
    · exact congrArg p (D.li e)
    · obtain ⟨s,rfl,rfl⟩ := (D.seam x y).mp e
      exact he s
    · obtain ⟨s,rfl,rfl⟩ := (D.seam y x).mp e.symm
      exact (he s).symm
    · exact congrArg q (D.ri e)
  obtain ⟨k,hk⟩ := descend_func D.joint_surj hf
  exact ⟨k,fun x => hk (.inl x),fun y => hk (.inr y)⟩

lemma continuous_paste {Y : Type*} [TopologicalSpace Y] {k : RoundDisk → Y}
    (hl : Continuous (k ∘ l)) (hr : Continuous (k ∘ r)) : Continuous k := by
  have hc : Continuous (joint l r) := D.lc.sumElim D.rc
  have hq := Topology.IsQuotientMap.of_surjective_continuous D.joint_surj hc
  apply hq.continuous_iff.mpr
  rw [show k ∘ joint l r = Sum.elim (k ∘ l) (k ∘ r) by funext t; cases t <;> rfl]
  exact hl.sumElim hr

end CutDisk

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
