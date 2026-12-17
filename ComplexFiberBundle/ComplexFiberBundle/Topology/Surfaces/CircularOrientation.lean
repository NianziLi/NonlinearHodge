import ComplexFiberBundle.Topology.Surfaces.CircleComplementArc

noncomputable section
open Set Metric Filter
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

def turn (b : Bool) (s : I) : I := if b then σ s else s

lemma turn_twice (b : Bool) (s : I) : turn b (turn b s) = s := by
  cases b <;> simp [turn]

lemma turn_continuous (b : Bool) : Continuous (turn b) := by
  cases b
  · exact continuous_id
  · exact unitInterval.continuous_symm

lemma turn_inside (b : Bool) {s : I} (hs : s.val ∈ Ioo (0:ℝ) 1) :
    (turn b s).val ∈ Ioo (0:ℝ) 1 := by
  cases b
  · exact hs
  change 1 - s.val ∈ Ioo (0:ℝ) 1
  exact ⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩

/-- Counterclockwise traversal is expressed by a strictly increasing
continuous lift of the angular coordinate. -/
def Ascending (a : I → ℂ) : Prop :=
  ∃ θ : I → ℝ, Continuous θ ∧ StrictMono θ ∧ ∀ s, (Circle.exp (θ s) : ℂ) = a s

lemma choose_direction {a : I → ℂ} (ha : Continuous a) (hi : Function.Injective a)
    (hc : ∀ t, a t ∈ sphere (0:ℂ) 1) : ∃ b : Bool, Ascending (a ∘ turn b) := by
  let A : C(I, Circle) := ⟨fun t => ⟨a t,hc t⟩,ha.subtype_mk _⟩
  obtain ⟨x,hx⟩ := Circle.exp_surjective (A 0)
  obtain ⟨θ,hθ,_⟩ := Circle.isCoveringMap_exp.exists_path_lifts A x hx.symm
  have he (t) : (Circle.exp (θ t) : ℂ) = a t := congrArg Subtype.val (congrFun hθ t)
  have hθi : Function.Injective θ := fun s t hst =>
    hi (by rw [← he s,← he t,hst])
  rcases θ.continuous.strictMono_of_inj hθi with h|h
  · exact ⟨false,θ,θ.continuous,h,he⟩
  · exact ⟨true,θ ∘ σ,θ.continuous.comp unitInterval.continuous_symm,
      h.comp unitInterval.strictAnti_symm,fun t => he (σ t)⟩

lemma unitTime_lt : (0:I) < 1 := unitInterval.pos_iff_ne_zero.mpr one_ne_zero

lemma Ascending.common {a b : I → ℂ} (ha : Ascending a) (hb : Ascending b)
    (h : a 0 = b 0 ∨ a 1 = b 1) :
    ∃ s t : I, s.val ∈ Ioo (0:ℝ) 1 ∧ t.val ∈ Ioo (0:ℝ) 1 ∧ a s = b t := by
  obtain ⟨θ,hθ,hm,he⟩ := ha
  obtain ⟨φ,hφ,hn,hf⟩ := hb
  have aux (u : I) (δ : ℝ) (hu : a u = b u)
      (h₁ : θ u + δ ∈ Ioo (θ 0) (θ 1)) (h₂ : φ u + δ ∈ Ioo (φ 0) (φ 1)) :
      ∃ s t : I, s.val ∈ Ioo (0:ℝ) 1 ∧ t.val ∈ Ioo (0:ℝ) 1 ∧ a s = b t := by
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Ioo unitTime_lt.le hθ.continuousOn h₁
    obtain ⟨t,ht,ht'⟩ := intermediate_value_Ioo unitTime_lt.le hφ.continuousOn h₂
    refine ⟨s,t,⟨hs.1,hs.2⟩,⟨ht.1,ht.2⟩,?_⟩
    have hx : Circle.exp (θ u) = Circle.exp (φ u) := Subtype.ext
      ((he u).trans (hu.trans (hf u).symm))
    rw [← he,← hf,hs',ht',Circle.exp_add,Circle.exp_add,hx]
  have hδ : 0 < min (θ 1 - θ 0) (φ 1 - φ 0) :=
    lt_min (sub_pos.mpr (hm unitTime_lt)) (sub_pos.mpr (hn unitTime_lt))
  obtain ⟨δ,hδ₁,hδ₂⟩ := exists_between hδ
  obtain ⟨hα,hβ⟩ := lt_min_iff.mp hδ₂
  rcases h with h|h
  · exact aux 0 δ h ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
  · exact aux 1 (-δ) h ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩

structure CirclePieces {L : Type*} (a : L → I → ℂ) : Prop where
  continuous : ∀ i, Continuous (a i)
  injective : ∀ i, Function.Injective (a i)
  on_circle : ∀ i t, a i t ∈ sphere (0:ℂ) 1
  cover : ∀ z ∈ sphere (0:ℂ) 1, ∃ i t, a i t = z
  separate : ∀ i j (s t : I), s.val ∈ Ioo (0:ℝ) 1 → a i s = a j t → i = j
  positive : ∀ i, Ascending (a i)

namespace CirclePieces
variable {L : Type*} {a : L → I → ℂ}

lemma ends (h : CirclePieces a) {i j : L} (he : a i 0 = a j 0 ∨ a i 1 = a j 1) : i = j := by
  obtain ⟨s,t,hs,_,he⟩ := (h.positive i).common (h.positive j) he
  exact h.separate i j s t hs he

lemma endpoint (h : CirclePieces a) {i j : L} {s t : I}
    (hn : i ≠ j) (e : a i s = a j t) : s = 0 ∨ s = 1 := by
  rcases s.property.1.eq_or_lt with e|h₁
  · exact Or.inl (Subtype.ext e.symm)
  rcases s.property.2.eq_or_lt with e|h₂
  · exact Or.inr (Subtype.ext e)
  exact (hn (h.separate i j s t ⟨h₁,h₂⟩ e)).elim

lemma successor [Finite L] (h : CirclePieces a) (i : L) : ∃ j, a i 1 = a j 0 := by
  let J := {j | i ≠ j}
  let U := ⋃ j ∈ J, range (a j)
  have hc : IsClosed U := (Set.toFinite J).isClosed_biUnion fun j _ =>
    (isCompact_range (h.continuous j)).isClosed
  obtain ⟨b,hb,_,hC,_,h₁,_,hk⟩ :=
    circle_complement_arc (a i) (h.continuous i) (h.injective i) (h.on_circle i)
  have hs : b '' Ioo (0:I) 1 ⊆ U := by
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨j,t,ht⟩ := h.cover _ (hC s)
    have hn : i ≠ j := by
      rintro rfl
      obtain ⟨e,hh⟩ := hk t s ht
      subst t
      rcases hh with h'|h'
      · exact hs.1.ne' (Subtype.ext h')
      · exact hs.2.ne (Subtype.ext h')
    exact mem_biUnion (show j ∈ J from hn) (show b s ∈ range (a j) from ⟨t,ht⟩)
  have he : b 1 ∈ U := by
    have hm : (1:I) ∈ closure (Ioo (0:I) 1) := by
      rw [closure_Ioo unitTime_lt.ne]
      exact right_mem_Icc.mpr unitTime_lt.le
    exact closure_minimal hs hc ((hb.continuousOn (s := closure (Ioo (0:I) 1))).image_closure (mem_image_of_mem _ hm))
  rw [h₁] at he
  obtain ⟨j,hj,t,ht⟩ := mem_iUnion₂.mp he
  rcases h.endpoint (Ne.symm (show i ≠ j from hj)) ht with rfl|rfl
  · exact ⟨j,ht.symm⟩
  · exact (hj (h.ends (Or.inr ht.symm))).elim
end CirclePieces

/-- The cyclic listing uses standard successor modulo n. -/
theorem enumerate_orbit {L : Type*} (step : L → L) (hstep : Function.Injective step) (i : L)
    (hs : ∀ j k : L, ∃ n : ℕ, step^[n] j = k) :
    ∃ n : ℕ, 0 < n ∧ ∃ e : Fin n ≃ L,
      ∀ j k : Fin n, k.val = (j.val + 1) % n → step (e j) = e k := by
  classical
  have ht : ∃ n : ℕ, 0 < n ∧ step^[n] i = i := by
    obtain ⟨n,hn⟩ := hs (step i) i
    exact ⟨n+1,Nat.succ_pos _,(Function.iterate_succ_apply step n i).trans hn⟩
  let n := Nat.find ht
  have hn : 0 < n ∧ step^[n] i = i := Nat.find_spec ht
  let f : Fin n → L := fun j => step^[j.val] i
  have hj (j k : Fin n) (hl : j < k) (he : f j = f k) : False := by
    have h₁ : step^[j.val] i = step^[j.val] (step^[k.val-j.val] i) := by
      rw [← Function.iterate_add_apply,Nat.add_sub_of_le (le_of_lt hl)]
      exact he
    have h₂ : step^[k.val-j.val] i = i := ((hstep.iterate j.val) h₁).symm
    have h₃ : n ≤ k.val-j.val := Nat.find_min' ht ⟨Nat.sub_pos_of_lt hl,h₂⟩
    omega
  have hi : Function.Injective f := by
    intro j k he
    rcases lt_trichotomy j k with hl|hl|hl
    · exact (hj j k hl he).elim
    · exact hl
    · exact (hj k j hl he.symm).elim
  have hu : Function.Surjective f := by
    intro j
    let k := Nat.find (hs i j)
    have hk : step^[k] i = j := Nat.find_spec (hs i j)
    have hk' : k < n := by
      by_contra! h
      have h₁ : step^[k-n] i = j := by
        have h₂ := Function.iterate_add_apply step (k-n) n i
        rw [Nat.sub_add_cancel h,hn.2] at h₂
        exact h₂.symm.trans hk
      have h₃ : k ≤ k-n := Nat.find_min' (hs i j) h₁
      omega
    exact ⟨⟨k,hk'⟩,hk⟩
  refine ⟨n,hn.1,Equiv.ofBijective f ⟨hi,hu⟩,?_⟩
  intro j k he
  change step (step^[j.val] i) = step^[k.val] i
  rw [← Function.iterate_succ_apply' step j.val i,he]
  rcases (Nat.succ_le_of_lt j.isLt).eq_or_lt with h|h
  · rw [h,show j.val+1=n from h,Nat.mod_self,hn.2]
    rfl
  · rw [Nat.mod_eq_of_lt h]

namespace CirclePieces

variable {L : Type*} [Finite L] {a : L → I → ℂ}

theorem cyclic (h : CirclePieces a) :
    ∃ n : ℕ, 0 < n ∧ ∃ e : Fin n ≃ L,
      ∀ j k : Fin n, k.val = (j.val + 1) % n → a (e j) 1 = a (e k) 0 := by
  classical
  choose f hf using h.successor
  have hi : Function.Injective f := by
    intro i j he
    exact h.ends (Or.inr ((hf i).trans (he ▸ (hf j).symm)))
  have hu (i j : L) : ∃ n : ℕ, f^[n] i = j := by
    let U := range (fun n : ℕ => f^[n] i)
    have hcl : ∀ s ∈ U, f s ∈ U := by
      rintro _ ⟨n,rfl⟩
      exact ⟨n+1,Function.iterate_succ_apply' f n i⟩
    let g : U → U := fun s => ⟨f s.val,hcl _ s.property⟩
    have hg : Function.Injective g :=
      fun _ _ e => Subtype.ext (hi (congrArg Subtype.val e))
    have hprev (s : L) (hs : f s ∈ U) : s ∈ U := by
      obtain ⟨t,ht⟩ := Finite.surjective_of_injective hg ⟨f s,hs⟩
      have eq : t.val = s := hi (congrArg Subtype.val ht)
      exact eq ▸ t.property
    change j ∈ U
    by_contra hn
    let A := ⋃ k ∈ U, range (a k)
    let B := ⋃ k ∈ Uᶜ, range (a k)
    have ha : IsClosed A := (Set.toFinite U).isClosed_biUnion
      fun k _ => (isCompact_range (h.continuous k)).isClosed
    have hb : IsClosed B := (Set.toFinite Uᶜ).isClosed_biUnion
      fun k _ => (isCompact_range (h.continuous k)).isClosed
    have hs : sphere (0:ℂ) 1 ⊆ A ∪ B := by
      intro z hz
      obtain ⟨k,t,rfl⟩ := h.cover z hz
      by_cases hk : k ∈ U
      · exact Or.inl (mem_biUnion hk (mem_range_self _))
      · exact Or.inr (mem_biUnion (show k ∈ Uᶜ from hk) (mem_range_self _))
    have hd : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
    have hp := isPreconnected_sphere hd (0:ℂ) 1
    obtain ⟨z,_,hz,hz'⟩ := isPreconnected_closed_iff.mp hp A B ha hb hs
      ⟨a i 0,h.on_circle i 0,mem_biUnion (show i ∈ U from ⟨0,rfl⟩) (mem_range_self _)⟩
      ⟨a j 0,h.on_circle j 0,mem_biUnion (show j ∈ Uᶜ from hn) (mem_range_self _)⟩
    obtain ⟨s,h₁,u,rfl⟩ := mem_iUnion₂.mp hz
    obtain ⟨t,h₂,v,he⟩ := mem_iUnion₂.mp hz'
    have hst : t ≠ s := fun e => h₂ (e ▸ h₁)
    rcases h.endpoint hst he with rfl|rfl
    · apply h₂
      rcases h.endpoint hst.symm he.symm with rfl|rfl
      · exact (hst (h.ends (Or.inl he))).elim
      · have eq := h.ends (Or.inl (he.trans (hf s)))
        exact eq ▸ hcl _ h₁
    · apply h₂
      rcases h.endpoint hst.symm he.symm with rfl|rfl
      · have eq := h.ends (Or.inl ((hf t).symm.trans he))
        exact hprev t (eq ▸ h₁)
      · exact (hst (h.ends (Or.inr he))).elim
  obtain ⟨i,_⟩ := h.cover 1 (by simp)
  obtain ⟨n,hn,e,he⟩ := enumerate_orbit f hi i hu
  refine ⟨n,hn,e,fun j k hk => ?_⟩
  rw [hf,he j k hk]

end CirclePieces

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
