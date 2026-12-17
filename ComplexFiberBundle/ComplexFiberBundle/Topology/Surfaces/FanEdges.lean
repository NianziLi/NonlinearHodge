import ComplexFiberBundle.Topology.Surfaces.FanCoords

namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

open NzLean.HolomorphicConnections.PolygonFace
open scoped unitInterval

variable {g : ℕ}

theorem edge_ct (i : Side g) : Continuous (edge i) := by
  unfold edge
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  simp only [tri]
  split_ifs <;> fun_prop

theorem edge_next (i : Side g) : edge i 1 = edge (nextSide i) 0 := by
  apply Subtype.ext
  funext k
  simp [edge, tri]

theorem edge_inj (i j : Side g) (s t : I) (hs : s ≠ 0) (hs' : s ≠ 1)
    (h : edge i s = edge j t) : i = j ∧ s = t := by
  have hv : tri i (1 - s.val) s.val = tri j (1 - t.val) t.val := congrArg Subtype.val h
  have hi := congrFun hv (some i)
  have hn := congrFun hv (some (nextSide i))
  rw [tri_left] at hi
  rw [tri_right] at hn
  have hij : i = j := by
    by_contra hne
    have hj : i = nextSide j := by
      by_contra h'
      simp [tri, hne, h'] at hi
      exact hs' (Subtype.ext (by change s.val = 1; linarith))
    have hnj : nextSide i = j := by
      by_contra h'
      have h'' : nextSide i ≠ nextSide j := by rw [← hj]; exact fan_next_ne i
      simp [tri, h', h''] at hn
      exact hs hn
    exact fan_prev_ne_next i (by rw [hnj, hj, fan_prev_next])
  subst j
  rw [tri_right] at hn
  exact ⟨rfl, Subtype.ext hn⟩

theorem wedge_edge (i j : Side g) (s r t : I) (hr : r ≠ 0)
    (h : wedge i s r = (edge j t).val) :
    (s = 0 ∧ prevSide i = j ∧ (t : ℝ) = 1 - (r : ℝ)/4) ∨
    (s = 1 ∧ i = j ∧ (t : ℝ) = (r : ℝ)/4) := by
  have hr' : 0 < r.val := lt_of_le_of_ne r.2.1 (fun he => hr (Subtype.ext he.symm))
  have h1 : r.val ≤ 1 := r.2.2
  change wedge i s r = tri j (1 - t.val) t.val at h
  unfold wedge at h
  split at h
  · have hc := congrFun h none
    rw [tri_center, tri_center] at hc
    have hs : s = 0 := by
      apply Subtype.ext
      change s.val = 0
      exact (mul_eq_zero.mp (show r.val * s.val = 0 by linarith)).resolve_left hr'.ne'
    subst s
    let u : I := ⟨1 - r.val/4, by constructor <;> linarith⟩
    have hu : u ≠ 0 := fun he => by
      have hh : 1 - r.val / 4 = 0 := congrArg Subtype.val he
      linarith
    have hu' : u ≠ 1 := fun he => by
      have hh : 1 - r.val / 4 = 1 := congrArg Subtype.val he
      linarith
    have he : edge (prevSide i) u = edge j t := by
      apply Subtype.ext
      change tri (prevSide i) (1 - (1 - r.val/4)) (1 - r.val/4) = tri j _ _
      rw [← h]
      congr 1
      change 1 - (1 - r.val/4) = r.val/4 * (1 - 2 * 0)
      ring
    obtain ⟨hij, hut⟩ := edge_inj _ _ _ _ hu hu' he
    exact Or.inl ⟨rfl, hij, congrArg Subtype.val hut.symm⟩
  · have hc := congrFun h none
    rw [tri_center, tri_center] at hc
    have hs : s = 1 := by
      apply Subtype.ext
      change s.val = 1
      apply sub_eq_zero.mp
      exact (mul_eq_zero.mp (show r.val * (s.val - 1) = 0 by linarith)).resolve_left hr'.ne'
    subst s
    let u : I := ⟨r.val/4, by constructor <;> linarith⟩
    have hu : u ≠ 0 := fun he => by
      have hh : r.val / 4 = 0 := congrArg Subtype.val he
      linarith
    have hu' : u ≠ 1 := fun he => by
      have hh : r.val / 4 = 1 := congrArg Subtype.val he
      linarith
    have he : edge i u = edge j t := by
      apply Subtype.ext
      change tri i (1 - r.val/4) (r.val/4) = tri j _ _
      rw [← h]
      congr 1
      change r.val/4 = r.val/4 * (2 * 1 - 1)
      ring
    obtain ⟨hij, hut⟩ := edge_inj _ _ _ _ hu hu' he
    exact Or.inr ⟨rfl, hij, congrArg Subtype.val hut.symm⟩

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
