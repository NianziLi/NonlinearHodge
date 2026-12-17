import ComplexFiberBundle.Topology.Surfaces.CommutatorPolygonVertexLink
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

noncomputable section

open NzLean.HolomorphicConnections.PolygonFace
open scoped unitInterval

variable {g : ℕ}

private theorem fan_ra (b : Block g) : retreat (advance b) = b := by
  apply Fin.ext
  have hb : b.val < max g 1 := b.isLt
  change (if (advance b).val = 0 then max g 1 - 1 else (advance b).val - 1) = b.val
  by_cases h : b.val + 1 < max g 1
  · have ha : (advance b).val = b.val + 1 := by
      simp only [advance, ite_eq_left h]
    have hn : (advance b).val ≠ 0 := by omega
    rw [ite_eq_right hn]
    omega
  · have ha : (advance b).val = 0 := by
      simp only [advance, ite_eq_right h]
    rw [ite_eq_left ha]
    omega

private theorem fan_ar (b : Block g) : advance (retreat b) = b := by
  apply Fin.ext
  have hb := b.isLt
  simp only [advance, retreat]
  split_ifs <;> omega

@[simp] theorem fan_prev_next (i : Side g) : prevSide (nextSide i) = i := by
  rcases i with ⟨b,j⟩
  fin_cases j
  · rfl
  · rfl
  · rfl
  · exact Prod.ext (fan_ra b) rfl

@[simp] theorem fan_next_prev (i : Side g) : nextSide (prevSide i) = i := by
  rcases i with ⟨b,j⟩
  fin_cases j
  · exact Prod.ext (fan_ar b) rfl
  · rfl
  · rfl
  · rfl

@[simp] theorem fan_next_ne (i : Side g) : nextSide i ≠ i := by
  rcases i with ⟨b,j⟩
  fin_cases j <;> intro h <;> have hh := congrArg Prod.snd h <;> simp [nextSide] at hh

@[simp] theorem fan_prev_ne (i : Side g) : prevSide i ≠ i := by
  intro h
  have h' := congrArg nextSide h
  rw [fan_next_prev] at h'
  exact fan_next_ne i h'.symm

@[simp] theorem fan_prev_ne_next (i : Side g) : prevSide i ≠ nextSide i := by
  rcases i with ⟨b,j⟩
  fin_cases j <;> intro h <;> have hh := congrArg Prod.snd h <;> simp [nextSide, prevSide] at hh

abbrev Vec (g : ℕ) := Option (Side g) → ℝ

/-- Barycentric coordinates in the fan triangle indexed by i. -/
def tri (i : Side g) (a b : ℝ) : Vec g := fun k =>
  (if k = some i then a else 0) + (if k = some (nextSide i) then b else 0) +
  (if k = none then 1 - a - b else 0)

@[simp] theorem tri_left (i : Side g) (a b : ℝ) : tri i a b (some i) = a := by
  simp [tri, Ne.symm (fan_next_ne i)]

@[simp] theorem tri_right (i : Side g) (a b : ℝ) : tri i a b (some (nextSide i)) = b := by
  simp [tri]

@[simp] theorem tri_center (i : Side g) (a b : ℝ) : tri i a b none = 1-a-b := by
  simp [tri]

abbrev Fan (g : ℕ) := {v : Vec g // ∃ (i : Side g) (a b : ℝ),
  0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1 ∧ v = tri i a b}

def edge (i : Side g) (t : I) : Fan g :=
  ⟨tri i (1-(t:ℝ)) t, i, _, _, sub_nonneg.mpr t.2.2, t.2.1, by simp, rfl⟩

def peak (x : Fan g) : ℝ :=
  Finset.univ.sup' ⟨(firstBlock g, 0), Finset.mem_univ _⟩ (fun i : Side g => x.val (some i))

def wedge (i : Side g) (s r : I) : Vec g :=
  if (s:ℝ) ≤ 1/2 then tri (prevSide i) ((r:ℝ)/4 * (1-2*(s:ℝ))) (1-(r:ℝ)/4)
  else tri i (1-(r:ℝ)/4) ((r:ℝ)/4 * (2*(s:ℝ)-1))

end

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
