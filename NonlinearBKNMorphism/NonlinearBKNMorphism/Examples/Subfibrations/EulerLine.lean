import Mathlib

/-!
An auxiliary linear functional for finitely many open intervals. It counts the
left endpoints by taking the jump immediately to the right. The product of two
such counts has the Euler sign for open plane cells.
-/

noncomputable section
open Set Filter Topology
open scoped Classical

namespace NonlinearBKNMorphism.Subexamples.MultiSection.Euler

abbrev Test (X : Type*) := (X → ℤ) →ₗ[ℤ] ℤ

variable {X : Type*}

def mark (s : Set X) (x : X) : ℤ := if x ∈ s then 1 else 0

def weight (s : Set X) : ℤ := if s.Nonempty then 1 else 0

@[simp] theorem mark_in {x : X} {s : Set X} (h : x ∈ s) : mark s x = 1 := ite_eq_left h

@[simp] theorem mark_out {x : X} {s : Set X} (h : x ∉ s) : mark s x = 0 := ite_eq_right h

@[simp] theorem mark_empty : mark (∅ : Set X) = 0 := by ext x; simp [mark]

@[simp] theorem weight_empty : weight (∅ : Set X) = 0 := by simp [weight]

private theorem above {s : Set ℝ} (hs : IsOpen s) (hb : BddBelow s) {x : ℝ} (hx : x ∈ s) :
    sInf s < x := by
  have h : ∀ᶠ y in 𝓝[<] x, y ∈ s := mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hx)
  obtain ⟨y, hy, hyx⟩ := (h.and self_mem_nhdsWithin).exists
  exact lt_of_le_of_lt (csInf_le hb hy) hyx

private theorem jump {s : Set ℝ} (hs : IsOpen s) (hc : Convex ℝ s) (hb : BddBelow s)
    (x : ℝ) :
    ∀ᶠ y in 𝓝[>] x, mark s y - mark s x = if sInf s = x then weight s else 0 := by
  by_cases h : s.Nonempty
  · have gt : ∀ᶠ y in 𝓝[>] x, x < y := self_mem_nhdsWithin
    rcases lt_trichotomy (sInf s) x with hlt | rfl | hgt
    · rw [ite_eq_right hlt.ne]
      by_cases hx : x ∈ s
      · have hh : ∀ᶠ y in 𝓝[>] x, y ∈ s := mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hx)
        filter_upwards [hh] with y hy
        simp [hx, hy]
      · obtain ⟨z, hz, hzx⟩ := exists_lt_of_csInf_lt h hlt
        filter_upwards [gt] with y hy
        have hn : y ∉ s := fun hys => hx (hc.ordConnected.out hz hys ⟨hzx.le, hy.le⟩)
        simp [hx, hn]
    · obtain ⟨z, hz⟩ := h
      have hz' : sInf s < z := above hs hb hz
      have hn : sInf s ∉ s := fun he => (above hs hb he).false
      filter_upwards [gt, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz')] with y hy hyz
      obtain ⟨w, hw, hwy⟩ := exists_lt_of_csInf_lt ⟨z, hz⟩ hy
      have hym : y ∈ s := hc.ordConnected.out hw hz ⟨hwy.le, le_of_lt hyz⟩
      simp [hym, hn, weight, show s.Nonempty from ⟨z, hz⟩]
    · have hx : x ∉ s := fun hx => (above hs hb hx).asymm hgt
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hgt)] with y hy
      have hn : y ∉ s := fun hym => (above hs hb hym).asymm hy
      simp [hx, hn, hgt.ne']
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

/-- A simultaneous evaluation on a finite collection of open intervals. -/
theorem line {ι : Type*} [Finite ι] (U : ι → Set ℝ) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ i, Convex ℝ (U i)) (hb : ∀ i, BddBelow (U i)) :
    ∃ L : Test ℝ, ∀ i, L (mark (U i)) = weight (U i) := by
  let := Fintype.ofFinite ι
  have aux (x : ℝ) : ∃ y : ℝ, ∀ i,
      mark (U i) y - mark (U i) x = if sInf (U i) = x then weight (U i) else 0 :=
    (eventually_all.mpr fun i => jump (ho i) (hc i) (hb i) x).exists
  choose y hy using aux
  let T := Finset.univ.image (fun i => sInf (U i))
  let L : Test ℝ :=
    { toFun := fun f => ∑ x ∈ T, (f (y x) - f x)
      map_add' := by
        intro f g
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (by intros; ring)
      map_smul' := by
        intro a f
        simp [Pi.smul_apply, mul_sub, Finset.mul_sum] }
  refine ⟨L, fun i => ?_⟩
  change ∑ x ∈ T, (mark (U i) (y x) - mark (U i) x) = _
  have hm : sInf (U i) ∈ T := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  simp_rw [fun x => hy x i]
  simp [hm]

end NonlinearBKNMorphism.Subexamples.MultiSection.Euler
