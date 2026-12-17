import ComplexFiberBundle.Topology.Surfaces.PolygonEdgePresentation
import Mathlib.Data.List.FinRange

noncomputable section
open scoped unitInterval
open NzLean.HolomorphicConnections.PolygonEdgePresentation
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X Y : Type} [TopologicalSpace X] {x : X}

/-- An increasing clock for a closed path, allowing pauses in its traversal. -/
def Traverses (W : X → Y) (d : ℝ → Y) (p : Path x x) (u v : ℝ) : Prop :=
  ∃ r : Path u v, Monotone r ∧ ∀ t : I, W (p t) = d (r t)

private theorem clock_trans {u v w : ℝ} {p : Path u v} {q : Path v w}
    (hp : Monotone p) (hq : Monotone q) : Monotone (p.trans q) := by
  intro s t hst
  have h : s.val ≤ t.val := hst
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs with hs ht ht
  · apply hp
    exact mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
  · refine le_trans (hp (show _ ≤ (1 : I) from unitInterval.le_one _)) ?_
    refine le_trans (le_of_eq (p.target.trans q.source.symm)) ?_
    apply hq
    exact unitInterval.nonneg _
  · exact False.elim (hs (h.trans ht))
  · apply hq
    change 2 * s.val - 1 ≤ 2 * t.val - 1
    linarith

variable {W : X → Y} {d : ℝ → Y} {p q : Path x x} {u v w : ℝ}

lemma Traverses.join (hp : Traverses W d p u v) (hq : Traverses W d q v w) :
    Traverses W d (p.trans q) u w := by
  obtain ⟨a,ha,ea⟩ := hp
  obtain ⟨b,hb,eb⟩ := hq
  refine ⟨a.trans b, clock_trans ha hb, fun t => ?_⟩
  simp only [Path.trans_apply]
  split
  · exact ea _
  · exact eb _

lemma Traverses.hold (h : W x = d u) : Traverses W d (Path.refl x) u u :=
  ⟨Path.refl u, fun _ _ _ => le_rfl, fun _ => h⟩

lemma Traverses.step (h : ∀ t : I, W (p t) = d (u + t.val)) :
    Traverses W d p u (u + 1) := by
  let r : Path u (u+1) :=
    ⟨⟨fun t => u + t.val, by fun_prop⟩, show u + (0: I).val = u by simp, rfl⟩
  exact ⟨r, fun _ _ hst => add_le_add le_rfl hst, h⟩

private theorem attach_first (p : Path x x) (t : I) :
    attach p (halfEdge () false t) = p t := by
  change attach p (Tube.band (endA Unit) (endB Unit) (⟨((),false)⟩,t)) = p t
  by_cases h₀ : t = 0
  · subst t
    rw [Tube.bandZero, p.source]
    rfl
  by_cases h₁ : t = 1
  · subst t
    rw [Tube.bandOne, p.target]
    rfl
  rw [Tube.bandMid _ _ _ _ h₀ h₁]
  rfl

private theorem attach_second (p : Path x x) (t : I) :
    attach p (halfEdge () true t) = x := by
  change attach p (Tube.band (endA Unit) (endB Unit) (⟨((),true)⟩,t)) = x
  by_cases h₀ : t = 0
  · subst t
    rw [Tube.bandZero]
    rfl
  by_cases h₁ : t = 1
  · subst t
    rw [Tube.bandOne]
    rfl
  rw [Tube.bandMid _ _ _ _ h₀ h₁]
  rfl

theorem Traverses.attachment (hp : Traverses W d p u v) :
    Traverses (W ∘ attach p) d (edge ()) u v := by
  obtain ⟨a,ha,ea⟩ := hp
  have ev := ea 1
  rw [p.target, a.target] at ev
  have hm : Monotone (Path.refl v) := fun _ _ _ => le_rfl
  refine ⟨a.trans (Path.refl v), clock_trans ha hm, fun t => ?_⟩
  simp only [Function.comp_apply, edge, Path.trans_apply]
  split
  · rw [attach_first]
    exact ea _
  · rw [Path.symm_apply, Function.comp_apply, attach_second]
    exact ev

theorem Traverses.normalize {v : ℝ} (hv : 0 < v) (hp : Traverses W d p 0 v) :
    ∃ a : I → I, Continuous a ∧ Monotone a ∧ a 0 = 0 ∧ a 1 = 1 ∧
      ∀ t, W (p t) = d ((a t).val * v) := by
  obtain ⟨r,hr,er⟩ := hp
  have mem (t : I) : r t / v ∈ I := by
    have hb := hr (show (0:I) ≤ t from unitInterval.nonneg t)
    have he := hr (show t ≤ (1:I) from unitInterval.le_one t)
    rw [r.source] at hb
    rw [r.target] at he
    exact ⟨div_nonneg hb hv.le, (div_le_one hv).mpr he⟩
  refine ⟨fun t => ⟨_,mem t⟩, (r.continuous.div_const v).subtype_mk _,
    fun _ _ h => div_le_div_of_nonneg_right (hr h) hv.le, ?_, ?_, ?_⟩
  · exact Subtype.ext (show r 0 / v = 0 by rw [r.source, zero_div])
  · exact Subtype.ext (show r 1 / v = 1 by rw [r.target, div_self hv.ne'])
  · intro t
    change W (p t) = d (r t / v * v)
    rw [div_mul_cancel₀ _ hv.ne']
    exact er t

variable {g : ℕ} {F : Rose (Letter g) → Y}

/-- Each block consumes four angular units. The nested binary path
concatenation makes the four elapsed times unequal. -/
theorem readBlocks
    (hb : ∀ b : Fin g, Traverses F d (blockLoop b) (4 * b.val) (4 * (b.val + 1 : ℝ)))
    (he : F (vtx (Letter g)) = d (4 * g))
    (l : List (Fin g)) (n : ℕ) (hn : n + l.length = g)
    (hl : ∀ k (h : k < l.length), l[k].val = n + k) :
    Traverses F d (boundaryOn l) (4 * n) (4 * g) := by
  induction l generalizing n with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hn
    subst n
    exact Traverses.hold he
  | cons i l ih =>
    have hi : i.val = n := hl 0 (Nat.succ_pos _)
    have step := hb i
    rw [hi] at step
    have tail := ih (n+1) (by simp only [List.length_cons] at hn; omega) (by
      intro k hk
      have h := hl (k+1) (by simpa using hk)
      simp only [List.getElem_cons_succ] at h
      omega)
    rw [Nat.cast_add, Nat.cast_one] at tail
    exact step.join tail

theorem readWord
    (hb : ∀ b : Fin g, Traverses F d (blockLoop b) (4 * b.val) (4 * (b.val + 1 : ℝ)))
    (he : F (vtx (Letter g)) = d (4 * g)) :
    Traverses (F ∘ attach (boundary g)) d (edge ()) 0 (4 * g) := by
  have h := readBlocks hb he (List.finRange g) 0 (by simp) (by intros; simp)
  rw [Nat.cast_zero, mul_zero] at h
  exact h.attachment

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
