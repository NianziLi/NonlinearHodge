import ComplexFiberBundle.Topology.Surfaces.SurfaceSignedPolygon

noncomputable section
open Set Metric
open scoped unitInterval

namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts

/-- Consecutive endpoints of a path list agree. -/
def Links {α : Type*} (a : α → I → RoundDisk) : List α → RoundDisk → RoundDisk → Prop
  | [], x, y => x = y
  | i :: w, x, y => x = a i 0 ∧ Links a w (a i 1) y

/-- Boundary parametrization by a cyclically ordered list of closed arcs. -/
structure Frame {α : Type*} (w : List α) (a : α → I → RoundDisk) : Prop where
  continuous : ∀ i ∈ w, Continuous (a i)
  injective : ∀ i ∈ w, Function.Injective (a i)
  on_circle : ∀ i ∈ w, ∀ t, (a i t).val ∈ sphere (0:ℂ) 1
  cover : ∀ z : RoundDisk, z.val ∈ sphere (0:ℂ) 1 → ∃ i ∈ w, ∃ t, a i t = z
  separate : ∀ i ∈ w, ∀ j ∈ w, ∀ (s t : I), s.val ∈ Ioo (0:ℝ) 1 → a i s = a j t → i = j
  starts : ∀ i ∈ w, ∀ j ∈ w, a i 0 = a j 0 → i = j
  closes : ∃ x, Links a w x x

open Real

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

private theorem links_rows {α : Type*} (a : α → I → RoundDisk) (w : List α)
    (v : ℕ → RoundDisk)
    (h : ∀ k (hk : k < w.length), a w[k] 0 = v k ∧ a w[k] 1 = v (k+1)) :
    Links a w (v 0) (v w.length) := by
  induction w generalizing v with
  | nil => rfl
  | cons i w ih =>
    have h₀ : a i 0 = v 0 ∧ a i 1 = v 1 := h 0 (by simp)
    rw [Links,h₀.2]
    exact ⟨h₀.1.symm,ih (fun k => v (k+1)) (fun k hk => h (k+1) (by simpa using hk))⟩

private def rimPoint (s : ℝ) : RoundDisk :=
  ⟨(Circle.exp s : ℂ),sphere_subset_closedBall (Circle.exp s).property⟩

private lemma rimPoint_continuous : Continuous rimPoint :=
  (continuous_subtype_val.comp Circle.exp.continuous).subtype_mk _

private lemma rimPoint_closed : rimPoint 0 = rimPoint (2*π) := by
  apply Subtype.ext
  exact congrArg (fun z : Circle => z.val) (show Circle.exp 0 = Circle.exp (2*π) by simp)

private lemma rimPoint_cover (z : RoundDisk) (hz : z.val ∈ sphere (0:ℂ) 1) :
    ∃ s ∈ Ico (0:ℝ) (2*π), rimPoint s = z := by
  obtain ⟨s,hs,e⟩ := (Circle.periodic_exp.image_Icc Real.two_pi_pos 0).symm ▸
    (show (⟨z.val,hz⟩ : Circle) ∈ range Circle.exp from Circle.exp_surjective _)
  rw [zero_add] at hs
  have he : rimPoint s = z := Subtype.ext (congrArg (fun y : Circle => y.val) e)
  rcases hs.2.eq_or_lt with h|h
  · exact ⟨0,⟨le_rfl,Real.two_pi_pos⟩,rimPoint_closed.trans (h ▸ he)⟩
  exact ⟨s,⟨hs.1,h⟩,he⟩

private theorem rimPoint_inside {s t : ℝ}
    (hs : s ∈ Ioo (0:ℝ) (2*π)) (ht : t ∈ Icc (0:ℝ) (2*π))
    (h : rimPoint s = rimPoint t) : s = t := by
  have he : Circle.exp s = Circle.exp t := Circle.ext (congrArg (fun y : RoundDisk => y.val) h)
  have hπ : 2*π - 0 ≤ 2*π := by simp
  by_cases h₀ : t = 0
  · exact Circle.exp_injOn_Ico hπ ⟨hs.1.le,hs.2⟩
      ⟨ht.1,h₀.symm ▸ Real.two_pi_pos⟩ he
  exact Circle.exp_injOn_Ioc hπ ⟨hs.1,hs.2.le⟩ ⟨lt_of_le_of_ne ht.1 (Ne.symm h₀),ht.2⟩ he

private lemma index_identified {i j : ℕ} {s t : I}
    (hs : s.val ∈ Ioo (0:ℝ) 1) (he : (i:ℝ) + s.val = (j:ℝ) + t.val) :
    i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have hij : (i:ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt h)
    linarith [hs.2,t.property.1]
  · exact h
  · have hji : (j:ℝ) + 1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt h)
    linarith [hs.1,t.property.2]

/-- The equal-angle arcs follow the order of the word and traverse
the unit circle counterclockwise, including for a two-letter word. -/
theorem regularFrame_ascending {α : Type*} {w : List α} (hn : w.Nodup)
    (hl : 2 ≤ w.length) :
    ∃ a, Frame w a ∧ ∀ i ∈ w, Ascending (fun t => (a i t).val) := by
  classical
  let c : ℝ := 2 * π / w.length
  have hlen : 1 < (w.length : ℝ) := by exact_mod_cast (show 1 < w.length from hl)
  have hlen' := zero_lt_one.trans hlen
  have hc : 0 < c := div_pos Real.two_pi_pos hlen'
  have hprod : c * w.length = 2*π := div_mul_cancel₀ _ hlen'.ne'
  have hstep : c < 2*π := by
    simpa [hprod] using (mul_lt_mul_of_pos_left hlen hc)
  let θ (i : α) (t : I) := c * ((w.idxOf i : ℝ) + t.val)
  let a (i : α) (t : I) := rimPoint (θ i t)
  have hcont (i : α) : Continuous (θ i) := by unfold θ; fun_prop
  have hmono (i : α) : StrictMono (θ i) := fun s t h =>
    mul_lt_mul_of_pos_left (add_lt_add_right (show s.val < t.val from h) _) hc
  have hindex {i : α} (hi : i ∈ w) : (w.idxOf i : ℝ) + 1 ≤ w.length := by
    exact_mod_cast (Nat.succ_le_of_lt (List.idxOf_lt_length_iff.mpr hi))
  have hbd {i : α} (hi : i ∈ w) (t : I) : θ i t ∈ Icc (0:ℝ) (2*π) := by
    refine ⟨mul_nonneg hc.le (add_nonneg (Nat.cast_nonneg _) t.property.1),?_⟩
    exact (mul_le_mul_of_nonneg_left
      ((add_le_add le_rfl t.property.2).trans (hindex hi)) hc.le).trans_eq hprod
  have hstart {i : α} (hi : i ∈ w) : θ i 0 ∈ Ico (0:ℝ) (2*π) :=
    ⟨(hbd hi _).1,(hmono i (show (0:I) < 1 from
      unitInterval.pos_iff_ne_zero.mpr one_ne_zero)).trans_le (hbd hi _).2⟩
  refine ⟨a,?_,fun i _ => ⟨θ i,hcont i,hmono i,fun _ => rfl⟩⟩
  refine ⟨fun i _ => rimPoint_continuous.comp (hcont i),?_,
    fun i _ t => (Circle.exp (θ i t)).property,?_,?_,?_,?_⟩
  · intro i _ s t he
    have hm : θ i 1 - θ i 0 < 2*π := by
      change c * ((w.idxOf i : ℝ)+1) - c * ((w.idxOf i : ℝ)+0) < 2*π
      simp only [add_zero,mul_add,mul_one]
      linarith
    have ht (x : I) : θ i x ∈ Icc (θ i 0) (θ i 1) :=
      ⟨(hmono i).monotone unitInterval.nonneg',(hmono i).monotone unitInterval.le_one'⟩
    exact (hmono i).injective (Circle.exp_injOn_Icc hm (ht s) (ht t)
      (Circle.ext (congrArg (fun y : RoundDisk => y.val) he)))
  · intro z hz
    obtain ⟨s,hs,he⟩ := rimPoint_cover z hz
    let k := ⌊s/c⌋₊
    have hs' := div_nonneg hs.1 hc.le
    have hk : k < w.length := (Nat.floor_lt hs').mpr
      ((div_lt_iff₀ hc).mpr (by rw [mul_comm,hprod]; exact hs.2))
    let t : I := ⟨s/c - k,sub_nonneg.mpr (Nat.floor_le hs'),
      by have h : s/c < (k:ℝ) + 1 := Nat.lt_floor_add_one _; linarith⟩
    refine ⟨w[k],List.getElem_mem hk,t,?_⟩
    have ht : θ w[k] t = s := by
      change c * ((w.idxOf w[k] : ℝ) + (s/c - k)) = s
      rw [hn.idxOf_getElem k hk,add_sub_cancel,mul_div_cancel₀ s hc.ne']
    exact (congrArg rimPoint ht).trans he
  · intro i hi j hj s t hs he
    have h₁ : θ i s ∈ Ioo (0:ℝ) (2*π) :=
      ⟨(hbd hi 0).1.trans_lt (hmono i (show 0 < s from hs.1)),
        (hmono i (show s < 1 from hs.2)).trans_le (hbd hi 1).2⟩
    have h₂ := rimPoint_inside h₁ (hbd hj t) he
    exact (List.idxOf_inj hi).mp (index_identified hs (t:=t) (mul_left_cancel₀ hc.ne' h₂))
  · intro i hi j hj he
    have hr : θ i 0 = θ j 0 := Circle.exp_injOn_Ico (by simp)
      (hstart hi) (hstart hj) (Circle.ext (congrArg (fun y : RoundDisk => y.val) he))
    simp only [θ,add_left_inj,mul_right_inj' hc.ne'] at hr
    exact (List.idxOf_inj hi).mp (Nat.cast_injective (R:=ℝ) hr)
  · let v : ℕ → RoundDisk := fun k => rimPoint (c * k)
    have h₀ : v w.length = v 0 := by
      simp only [v,hprod,Nat.cast_zero,mul_zero]
      exact rimPoint_closed.symm
    have h : Links a w (v 0) (v w.length) := by
      apply links_rows
      intro k hk
      simp [a,θ,v,hn.idxOf_getElem k hk]
    exact ⟨v 0,h₀ ▸ h⟩

theorem regularFrame {α : Type*} {w : List α} (hn : w.Nodup) (hl : 2 ≤ w.length) :
    ∃ a, Frame w a := by
  obtain ⟨a,h,_⟩ := regularFrame_ascending hn hl
  exact ⟨a,h⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
