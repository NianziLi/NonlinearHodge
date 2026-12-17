import ComplexFiberBundle.Geometry.HodgeVariation.FlatSectionLimits
import ComplexFiberBundle.Geometry.HodgeVariation.LocalLpOverlap
import Batteries.Tactic.OpenPrivate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
set_option maxHeartbeats 2400000
open private scalar_l2_change from ComplexFiberBundle.Geometry.HodgeVariation.LocalLpOverlap

def Vanishing (K : Set ℂ) (f : ℕ → ℂ → ℂ) : Prop :=
  (∀ n, ContinuousOn (f n) K) ∧
    Tendsto (fun n => lpNorm (f n) 2 (volume.restrict K)) atTop (𝓝 0)

namespace Vanishing

variable {K D : Set ℂ} {f g : ℕ → ℂ → ℂ}

theorem congr (h : Vanishing K f) (hm : IsCompact K)
    (he : ∀ n z, z ∈ K → f n z = g n z) : Vanishing K g := by
  refine ⟨fun n => (h.1 n).congr (fun z hz => (he n z hz).symm),?_⟩
  refine h.2.congr' (Eventually.of_forall fun n => ?_)
  change lpNorm (f n) 2 (volume.restrict K) = lpNorm (g n) 2 (volume.restrict K)
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae
    ((ae_restrict_mem hm.measurableSet).mono fun z hz => he n z hz))

theorem mono (h : Vanishing K f) (hm : IsCompact K) (hd : D ⊆ K) : Vanishing D f :=
  ⟨fun n => (h.1 n).mono hd,squeeze_zero (fun _ => lpNorm_nonneg)
    (fun n => lp_subset (lp_compact hm (h.1 n)) hd) h.2⟩

theorem sub (h : Vanishing K f) (h' : Vanishing K g) (hm : IsCompact K) :
    Vanishing K (fun n z => f n z - g n z) := by
  refine ⟨fun n => (h.1 n).sub (h'.1 n),squeeze_zero
    (g := fun n => lpNorm (f n) 2 (volume.restrict K) + lpNorm (g n) 2 (volume.restrict K))
    (fun _ => lpNorm_nonneg) ?_ ?_⟩
  · exact fun n => lpNorm_sub_le (g := g n) (lp_compact hm (h.1 n)) (by norm_num)
  · simpa only [zero_add] using h.2.add h'.2

theorem add (h : Vanishing K f) (h' : Vanishing K g) (hm : IsCompact K) :
    Vanishing K (fun n z => f n z + g n z) := by
  refine ⟨fun n => (h.1 n).add (h'.1 n),squeeze_zero
    (g := fun n => lpNorm (f n) 2 (volume.restrict K) + lpNorm (g n) 2 (volume.restrict K))
    (fun _ => lpNorm_nonneg) ?_ ?_⟩
  · exact fun n => lpNorm_add_le (g := g n) (lp_compact hm (h.1 n)) (by norm_num)
  · simpa only [zero_add] using h.2.add h'.2

theorem sum {α : Type*} [Fintype α] {v : α → ℕ → ℂ → ℂ}
    (hm : IsCompact K) (hv : ∀ a, Vanishing K (v a)) :
    Vanishing K (fun n z => ∑ a, v a n z) := by
  classical
  have h (S : Finset α) : Vanishing K (fun n z => ∑ a ∈ S, v a n z) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty,Vanishing,lpNorm_fun_zero] using
        (show (∀ _ : ℕ, ContinuousOn (fun _ : ℂ => (0:ℂ)) K) ∧
          Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) from ⟨fun _ => continuousOn_const,tendsto_const_nhds⟩)
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hv a).add ih hm
  exact h _

theorem transport (T : OpenPartialHomeomorph ℂ ℂ)
    (hm : IsCompact K) (ht : K ⊆ T.source)
    (hd : ∀ w ∈ T.target, ContDiffAt ℝ 1 T.symm w)
    {a : ℂ → ℂ} (ha : ContinuousOn a K) (h : Vanishing (T '' K) f) :
    Vanishing K (fun n z => f n (T z) * a z) := by
  obtain ⟨C,_,hC⟩ := scalar_l2_change T hm ht hd ha
  refine ⟨fun n => ((h.1 n).comp (T.continuousOn.mono ht) (mapsTo_image _ _)).mul ha,
    squeeze_zero (fun _ => lpNorm_nonneg) (fun n => hC _ (h.1 n)) ?_⟩
  simpa only [mul_zero] using h.2.const_mul C

theorem mul (h : Vanishing K f) (hm : IsCompact K) {a : ℂ → ℂ} (ha : ContinuousOn a K) :
    Vanishing K (fun n z => f n z * a z) := by
  exact transport (OpenPartialHomeomorph.refl ℂ) hm (subset_univ _)
    (fun _ _ => contDiffAt_id) ha (by simpa using h)

theorem of_local (hm : IsCompact K)
    (h : ∀ z ∈ K, ∃ A ∈ 𝓝 z, IsCompact A ∧ Vanishing A f) :
    Vanishing K f := by
  let p := fun S => ∃ A, S ⊆ A ∧ IsCompact A ∧ Vanishing A f
  have hp : p K := by
    refine hm.induction_on (p := p) ?_ ?_ ?_ ?_
    · exact ⟨∅,Subset.rfl,isCompact_empty,fun n => continuousOn_empty _,by simp⟩
    · rintro S T hs ⟨A,hA,hk⟩
      exact ⟨A,hs.trans hA,hk⟩
    · rintro S T ⟨A,hA,ha,fa⟩ ⟨B,hB,hb,fb⟩
      refine ⟨A ∪ B,union_subset_union hA hB,ha.union hb,
        fun n => (fa.1 n).union_of_isClosed (fb.1 n) ha.isClosed hb.isClosed,?_⟩
      refine squeeze_zero (fun _ => lpNorm_nonneg) (fun n =>
        lp_union ha.measurableSet hb.measurableSet
          (lp_compact ha (fa.1 n)) (lp_compact hb (fb.1 n))) ?_
      simpa only [zero_add] using fa.2.add fb.2
    · intro z hz
      obtain ⟨A,hA,ha⟩ := h z hz
      exact ⟨A,mem_nhdsWithin_of_mem_nhds hA,A,Subset.rfl,ha⟩
  obtain ⟨A,hA,ha,fa⟩ := hp
  exact fa.mono ha hA

end Vanishing

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
