import ComplexFiberBundle.Topology.Surfaces.FanCoords

namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

noncomputable section

open NzLean.HolomorphicConnections.PolygonFace
open scoped unitInterval

variable {g : ℕ}

instance fanCompact : CompactSpace (Fan g) := by
  let K : Set (ℝ × ℝ) := (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∩ {q | q.1 + q.2 ≤ 1}
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
  let f (i : Side g) (q : ℝ × ℝ) := tri i q.1 q.2
  have hc (i : Side g) : Continuous (f i) := by
    apply continuous_pi
    intro k
    simp only [f, tri]
    split_ifs <;> fun_prop
  have hset : {v : Vec g | ∃ i a b, 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1 ∧ v = tri i a b} =
      ⋃ i : Side g, f i '' K := by
    ext v
    constructor
    · rintro ⟨i,a,b,ha,hb,hab,h⟩
      refine Set.mem_iUnion.mpr ⟨i, (a,b), ?_, h.symm⟩
      exact ⟨⟨⟨ha, by change a ≤ 1; linarith⟩,⟨hb, by change b ≤ 1; linarith⟩⟩,hab⟩
    · intro hv
      obtain ⟨i, q, hq, h⟩ := Set.mem_iUnion.mp hv
      exact ⟨i, q.1, q.2, hq.1.1.1, hq.1.2.1, hq.2, h.symm⟩
  have hcomp := isCompact_iUnion (fun i => hK.image (hc i))
  rw [← hset] at hcomp
  exact isCompact_iff_compactSpace.mp hcomp

theorem peak_ct : Continuous (peak (g:=g)) := by
  exact Continuous.finset_sup'_apply (f := fun i : Side g => fun x : Fan g => x.val (some i))
    ⟨(firstBlock g, 0), Finset.mem_univ _⟩
    (fun i _ => (continuous_apply (some i)).comp continuous_subtype_val)

theorem peak_tri (x : Fan g) (i : Side g) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x.val = tri i a b) : peak x = max a b := by
  unfold peak
  rw [h]
  apply le_antisymm
  · apply Finset.sup'_le
    intro j _
    by_cases hj : j = i
    · subst j; simp
    by_cases hj' : j = nextSide i
    · subst j; simp
    simp [tri, hj, hj', le_max_iff, ha, hb]
  · apply max_le
    · simpa using Finset.le_sup' (fun j : Side g => tri i a b (some j)) (Finset.mem_univ i)
    · simpa using Finset.le_sup' (fun j : Side g => tri i a b (some j))
        (Finset.mem_univ (nextSide i))

private theorem fan_scale {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    ∃ u : I, b * (u : ℝ) = a := by
  by_cases h0 : b = 0
  · exact ⟨0, by simp; linarith⟩
  have hpos : 0 < b := lt_of_le_of_ne (ha.trans hb) (Ne.symm h0)
  exact ⟨⟨a / b, div_nonneg ha hpos.le, (div_le_iff₀ hpos).mpr (by simpa)⟩, mul_div_cancel₀ a h0⟩

theorem wedge_surj (x : Fan g) (hx : 3/4 ≤ peak x) : ∃ i t r, x.val = wedge i t r := by
  obtain ⟨i, a, b, ha, hb, hab, h⟩ := x.property
  rw [peak_tri x i a b ha hb h, le_max_iff] at hx
  rw [h]
  rcases hx with hx | hx
  · let r : I := ⟨4*(1-a), by constructor <;> linarith⟩
    have hr : (r:ℝ)/4 = 1-a := by change 4*(1-a)/4 = _; ring
    obtain ⟨u, hu⟩ := fan_scale hb (show b ≤ 1-a by linarith)
    have hu₀ := u.property.1
    have hu₁ := u.property.2
    let t : I := ⟨(1+(u:ℝ))/2, by constructor <;> linarith⟩
    have ht : (t:ℝ) = (1+(u:ℝ))/2 := rfl
    refine ⟨i,t,r,?_⟩
    unfold wedge
    rw [hr, ht, sub_sub_cancel]
    split
    · have hu' : (u : ℝ) = 0 := by linarith
      rw [hu', mul_zero] at hu
      rw [hu', ← hu]
      have hzero : (1-a)*(1-2*((1+(0:ℝ))/2)) = 0 := by ring
      rw [hzero]
      ext k
      simp [tri]
    · rw [show 2 * ((1+(u:ℝ))/2) - 1 = (u:ℝ) by ring, hu]
  · let r : I := ⟨4*(1-b), by constructor <;> linarith⟩
    have hr : (r:ℝ)/4 = 1-b := by change 4*(1-b)/4 = _; ring
    obtain ⟨u, hu⟩ := fan_scale ha (show a ≤ 1-b by linarith)
    have hu₀ := u.property.1
    have hu₁ := u.property.2
    let t : I := ⟨(1-(u:ℝ))/2, by constructor <;> linarith⟩
    have ht : (t:ℝ) = (1-(u:ℝ))/2 := rfl
    refine ⟨nextSide i,t,r,?_⟩
    unfold wedge
    rw [hr, ht, sub_sub_cancel, ite_eq_left (by linarith), fan_prev_next,
      show 1 - 2 * ((1-(u:ℝ))/2) = (u:ℝ) by ring, hu]

end

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
