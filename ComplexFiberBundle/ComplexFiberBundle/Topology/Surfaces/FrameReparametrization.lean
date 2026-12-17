import ComplexFiberBundle.Topology.Surfaces.RegularDiskFrame

noncomputable section
open Set Metric Filter
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {α : Type*} {a b : α → I → RoundDisk}
  {w u v : List α} {x y : RoundDisk} {i j : α}

namespace Links

lemma append_iff : Links a (u ++ v) x y ↔ ∃ z, Links a u x z ∧ Links a v z y := by
  induction u generalizing x with
  | nil => simp [Links]
  | cons k u ih =>
    simp only [List.cons_append,Links,ih]
    exact ⟨fun h => by obtain ⟨h₀,z,h₁,h₂⟩ := h; exact ⟨z,⟨h₀,h₁⟩,h₂⟩,
      fun ⟨z,⟨h₀,h₁⟩,h₂⟩ => ⟨h₀,z,h₁,h₂⟩⟩

lemma append {z : RoundDisk} (h : Links a u x z) (k : Links a v z y) :
    Links a (u ++ v) x y := append_iff.mpr ⟨z,h,k⟩

lemma post (h : Links a w x y) (f : RoundDisk → RoundDisk)
    (hb : ∀ k ∈ w, ∀ s, b k s = f (a k s)) : Links b w (f x) (f y) := by
  induction w generalizing x with
  | nil => exact congrArg f h
  | cons k w ih =>
    rw [Links] at h ⊢
    rw [hb k (by simp),hb k (by simp),h.1]
    exact ⟨rfl,ih h.2 (fun l hl => hb l (List.mem_cons_of_mem _ hl))⟩

lemma successor_or_end {x' y' : RoundDisk} (h : Links a w x y)
    (k : Links b w x' y') (hi : i ∈ w) :
    (a i 1 = y ∧ b i 1 = y') ∨ ∃ j ∈ w, a i 1 = a j 0 ∧ b i 1 = b j 0 := by
  induction w generalizing x x' with
  | nil => simp at hi
  | cons l w ih =>
    rw [Links] at h k
    rcases List.mem_cons.mp hi with rfl|hi
    · cases w with
      | nil => exact Or.inl ⟨h.2,k.2⟩
      | cons j w => exact Or.inr ⟨j,by simp,(show _ ∧ _ from h.2).1,(show _ ∧ _ from k.2).1⟩
    · rcases ih h.2 k.2 hi with he|⟨j,hj,he⟩
      · exact Or.inl he
      · exact Or.inr ⟨j,List.mem_cons_of_mem _ hj,he⟩

lemma segment (a : α → I → RoundDisk) (w : List α) (p : ℕ → RoundDisk)
    (h : ∀ k : ℕ, ∀ hk : k < w.length,
      a w[k] 0 = p k ∧ a w[k] 1 = p (k+1)) : Links a w (p 0) (p w.length) := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih =>
    obtain ⟨h₀,h₁⟩ := h 0 (by simp)
    rw [Links]
    refine ⟨h₀.symm,?_⟩
    change a i 1 = p 1 at h₁
    rw [h₁]
    exact ih (fun k => p (k+1)) (fun k hk => h (k+1) (by simpa using hk))

end Links

namespace Frame

theorem cycle (h : Frame (u ++ v) a) : Frame (v ++ u) a := by
  have he (i : α) : i ∈ v ++ u ↔ i ∈ u ++ v := by simp [or_comm]
  obtain ⟨x,hx⟩ := h.closes
  obtain ⟨z,hu,hv⟩ := Links.append_iff.mp hx
  refine ⟨fun i hi => h.continuous i ((he i).mp hi),
    fun i hi => h.injective i ((he i).mp hi),
    fun i hi => h.on_circle i ((he i).mp hi),?_,
    fun i hi j hj => h.separate i ((he i).mp hi) j ((he j).mp hj),
    fun i hi j hj => h.starts i ((he i).mp hi) j ((he j).mp hj),z,hv.append hu⟩
  intro p hp
  obtain ⟨k,hk,ht⟩ := h.cover p hp
  exact ⟨k,(he k).mpr hk,ht⟩

lemma successor (h : Frame w a) (k : Frame w b) (hi : i ∈ w) :
    ∃ j ∈ w, a i 1 = a j 0 ∧ b i 1 = b j 0 := by
  obtain ⟨x,hx⟩ := h.closes
  obtain ⟨y,hy⟩ := k.closes
  rcases hx.successor_or_end hy hi with ⟨h₁,h₂⟩|hh
  · cases w with
    | nil => simp at hi
    | cons j w =>
      rw [Links] at hx hy
      exact ⟨j,by simp,h₁.trans hx.1,h₂.trans hy.1⟩
  exact hh

lemma endpoint (h : Frame w a) (hi : i ∈ w) (hj : j ∈ w)
    (hn : i ≠ j) {s t : I} (he : a i s = a j t) : s = 0 ∨ s = 1 := by
  rcases s.property.1.eq_or_lt with h₁|h₁
  · exact Or.inl (Subtype.ext h₁.symm)
  rcases s.property.2.eq_or_lt with h₂|h₂
  · exact Or.inr (Subtype.ext h₂)
  exact (hn (h.separate i hi j hj s t ⟨h₁,h₂⟩ he)).elim

lemma transfer (h : Frame w a) (k : Frame w b)
    (hi : i ∈ w) (hj : j ∈ w) {s t : I} (he : a i s = a j t) : b i s = b j t := by
  by_cases hn : i = j
  · subst j
    rw [h.injective i hi he]
  obtain ⟨p,hp,ha,hb⟩ := h.successor k hi
  obtain ⟨q,hq,hc,hd⟩ := h.successor k hj
  rcases h.endpoint hi hj hn he with rfl|rfl <;>
    rcases h.endpoint hj hi (Ne.symm hn) he.symm with rfl|rfl
  · exact (hn (h.starts i hi j hj he)).elim
  · rw [hd,h.starts i hi q hq (he.trans hc)]
  · rw [hb,h.starts p hp j hj (ha.symm.trans he)]
  · rw [hb,hd,h.starts p hp q hq (ha.symm.trans (he.trans hc))]

end Frame

theorem descend_func {X Y Z : Type*} {q : X → Y} {g : X → Z}
    (hs : Function.Surjective q) (he : ∀ x y, q x = q y → g x = g y) :
    ∃ k : Y → Z, ∀ x, k (q x) = g x := by
  choose h hh using hs
  exact ⟨g ∘ h,fun x => he _ _ (hh _)⟩

theorem descend_cont {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace X] [T2Space Y] {q : X → Y} {g : X → Z}
    (hc : Continuous q) (hs : Function.Surjective q) (hg : Continuous g)
    (he : ∀ x y, q x = q y → g x = g y) :
    ∃ k : Y → Z, Continuous k ∧ ∀ x, k (q x) = g x := by
  obtain ⟨k,hk⟩ := descend_func hs he
  have hq := Topology.IsQuotientMap.of_surjective_continuous hs hc
  refine ⟨k,hq.continuous_iff.mpr ?_,hk⟩
  rw [show k ∘ q = g from funext hk]
  exact hg

namespace Frame
abbrev Parameters (w : List α) := Σ _i : {i // i ∈ w}, I

def value (h : Frame w a) (p : Parameters w) : ↥(sphere (0:ℂ) 1) :=
  ⟨(a p.1.val p.2).val,h.on_circle _ p.1.property p.2⟩

lemma value_cont (h : Frame w a) : Continuous h.value :=
  continuous_sigma_iff.mpr fun i =>
    (continuous_subtype_val.comp (h.continuous i.val i.property)).subtype_mk _

lemma value_surj (h : Frame w a) : Function.Surjective h.value := by
  intro z
  obtain ⟨i,hi,t,ht⟩ := h.cover ⟨z.val,sphere_subset_closedBall z.property⟩ z.property
  exact ⟨⟨⟨i,hi⟩,t⟩,Subtype.ext (show (a i t).val = z.val from congrArg Subtype.val ht)⟩

lemma value_transfer (h : Frame w a) (k : Frame w b) (p q : Parameters w)
    (he : h.value p = h.value q) : k.value p = k.value q := by
  have he' : a p.1.val p.2 = a q.1.val q.2 := Subtype.ext (show (h.value p).val = (h.value q).val from congrArg Subtype.val he)
  apply Subtype.ext
  change (b p.1.val p.2).val = (b q.1.val q.2).val
  exact congrArg Subtype.val (h.transfer k p.1.property q.1.property he')

theorem disk_equiv (h : Frame w a) (k : Frame w b) :
    ∃ e : RoundDisk ≃ₜ RoundDisk, ∀ i ∈ w, ∀ t, e (a i t) = b i t := by
  have hf : {i | i ∈ w}.Finite := w.finite_toSet
  have := hf.to_subtype
  obtain ⟨g,hg,he⟩ := descend_cont h.value_cont h.value_surj k.value_cont (h.value_transfer k)
  have hb : Function.Bijective g := by
    constructor
    · intro z u
      obtain ⟨p,rfl⟩ := h.value_surj z
      obtain ⟨q,rfl⟩ := h.value_surj u
      rw [he,he]
      exact k.value_transfer h p q
    · intro z
      obtain ⟨p,rfl⟩ := k.value_surj z
      exact ⟨_,he p⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hb) hg
  refine ⟨diskRadialExtension e,?_⟩
  intro i hi t
  apply Subtype.ext
  rw [diskRadialExtension_boundary e (a i t) (h.on_circle i hi t)]
  exact congrArg Subtype.val (he ⟨⟨i,hi⟩,t⟩)

end Frame

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
