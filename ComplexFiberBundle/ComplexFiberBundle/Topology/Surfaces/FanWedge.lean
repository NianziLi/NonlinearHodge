import ComplexFiberBundle.Topology.Surfaces.FanCoords

namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
noncomputable section
open NzLean.HolomorphicConnections.PolygonFace
open scoped unitInterval
variable {g : ℕ}

private theorem incoming_le (s r : I) :
    (r:ℝ)/4 * (1-2*(s:ℝ)) ≤ (r:ℝ)/4 :=
  mul_le_of_le_one_right (by linarith [r.2.1]) (by linarith [s.2.1])

private theorem outgoing_le (s r : I) :
    (r:ℝ)/4 * (2*(s:ℝ)-1) ≤ (r:ℝ)/4 :=
  mul_le_of_le_one_right (by linarith [r.2.1]) (by linarith [s.2.2])

/-- Parameterization of the truncated corner with central vertex i.
The transverse path starts on the incoming side and ends on the outgoing side. -/
def point (i : Side g) (s r : I) : Fan g := by
  refine ⟨wedge i s r, ?_⟩
  unfold wedge
  split
  · refine ⟨prevSide i, _, _, ?_, ?_, ?_, rfl⟩
    · exact mul_nonneg (by linarith [r.2.1]) (by linarith)
    · linarith [r.2.2]
    · linarith [incoming_le s r]
  · refine ⟨i, _, _, ?_, ?_, ?_, rfl⟩
    · linarith [r.2.2]
    · exact mul_nonneg (by linarith [r.2.1]) (by linarith)
    · linarith [outgoing_le s r]

private theorem tri_ct {X : Type} [TopologicalSpace X] (i : Side g) {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun x => tri i (a x) (b x)) := by
  apply continuous_pi
  intro k
  unfold tri
  split_ifs <;> fun_prop

theorem point_ct (i : Side g) : Continuous (fun p : I × I => point i p.1 p.2) := by
  apply Continuous.subtype_mk
  unfold wedge
  apply Continuous.if_le
  · apply tri_ct <;> fun_prop
  · apply tri_ct <;> fun_prop
  · fun_prop
  · exact continuous_const
  · intro p hp
    funext k
    change (p.1 : ℝ) = 1/2 at hp
    simp [tri, hp]

theorem wedge_peak (i : Side g) (s r : I) :
    wedge i s r (some i) = 1 - (r:ℝ)/4 := by
  unfold wedge
  split
  · simpa only [fan_next_prev] using tri_right (prevSide i) ((r:ℝ)/4*(1-2*(s:ℝ))) (1-(r:ℝ)/4)
  · exact tri_left _ _ _

private theorem wedge_other (i j : Side g) (s r : I) (h : j ≠ i) :
    wedge i s r (some j) ≤ (r:ℝ)/4 := by
  unfold wedge
  split
  · simp [tri, h]
    split
    · exact incoming_le s r
    · linarith [r.2.1]
  · simp [tri, h]
    split
    · exact outgoing_le s r
    · linarith [r.2.1]

private theorem wedge_difference (i : Side g) (s r : I) :
    wedge i s r (some (nextSide i)) - wedge i s r (some (prevSide i)) =
      (r:ℝ)/4 * (2*(s:ℝ)-1) := by
  unfold wedge
  split <;> simp [tri, Ne.symm (fan_prev_ne_next i)]
  ring

theorem point_inj (i j : Side g) (s t r u : I) (h : point i s r = point j t u) :
    r = u ∧ (r = 0 ∨ (i = j ∧ s = t)) := by
  have hw : wedge i s r = wedge j t u := congrArg Subtype.val h
  have hm := congrFun hw (some i)
  rw [wedge_peak] at hm
  have hij : i = j := by
    by_contra hn
    linarith only [hm, wedge_other j i t u hn, r.2.2, u.2.2]
  subst j
  rw [wedge_peak] at hm
  have hru : r = u := Subtype.ext (by linarith only [hm])
  subst u
  refine ⟨rfl, ?_⟩
  by_cases hr : r = 0
  · exact Or.inl hr
  refine Or.inr ⟨rfl, Subtype.ext ?_⟩
  have hdiff := wedge_difference i s r
  rw [hw, wedge_difference] at hdiff
  have hr' : (r:ℝ) ≠ 0 := fun he => hr (Subtype.ext he)
  have hst := mul_left_cancel₀ (div_ne_zero hr' (by norm_num : (4:ℝ) ≠ 0)) hdiff
  linarith only [hst]

end
end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

