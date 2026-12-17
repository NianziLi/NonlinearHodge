import ComplexFiberBundle.Topology.Surfaces.FanCoords
import ComplexFiberBundle.Topology.Surfaces.FanQuotient

namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

noncomputable section
open NzLean.HolomorphicConnections.PolygonFace
open scoped unitInterval

variable {g : ℕ}

theorem wedge_fiber
    (we : ∀ (i j : Side g) (s r t : I), r ≠ 0 → wedge i s r = (edge j t).val →
      (s = 0 ∧ prevSide i = j ∧ (t : ℝ) = 1 - (r : ℝ)/4) ∨
      (s = 1 ∧ i = j ∧ (t : ℝ) = (r : ℝ)/4))
    (i j : Side g) (s t r : I) (hr : r ≠ 0)
    (h : (∃ k l : Side g, wedge i s r = (edge k 0).val ∧ wedge j t r = (edge l 0).val) ∨
      (∃ k : Side g, ∃ v : I, wedge i s r = (edge k v).val ∧
        wedge j t r = (edge (pairedSide k) (unitInterval.symm v)).val)) :
    cornerClass (i,s) = cornerClass (j,t) := by
  have hr1 : (r : ℝ) ≤ 1 := r.2.2
  rcases h with ⟨k,l,hk,_⟩ | ⟨k,v,hk,hj⟩
  · rcases we i k s r 0 hr hk with ⟨_,_,he⟩ | ⟨_,_,he⟩
    · change (0 : ℝ) = 1 - (r : ℝ)/4 at he
      linarith
    · change (0 : ℝ) = (r : ℝ)/4 at he
      exact False.elim (hr (Subtype.ext (show (r : ℝ) = 0 by linarith)))
  · have h' := we j (pairedSide k) t r (unitInterval.symm v) hr hj
    rcases we i k s r v hr hk with ⟨rfl,hi,hv⟩ | ⟨rfl,hi,hv⟩ <;>
      rcases h' with ⟨rfl,hj',hv'⟩ | ⟨rfl,hj',hv'⟩
    · change 1 - (v : ℝ) = 1 - (r : ℝ)/4 at hv'
      linarith
    · have hji : cornerStep j = i := by
        rw [cornerStep, hj', pairedSide_involutive, ← hi, fan_next_prev]
      rw [cornerClass_join j, hji]
    · have hij : cornerStep i = j := by
        rw [cornerStep, hi, ← hj', fan_next_prev]
      rw [cornerClass_join i, hij]
    · change 1 - (v : ℝ) = (r : ℝ)/4 at hv'
      linarith

end
end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

