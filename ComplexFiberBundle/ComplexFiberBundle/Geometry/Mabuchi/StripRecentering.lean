import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeTest
import Mathlib.Tactic.Module

noncomputable section
open Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace StripTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniformize the local chart constants and shrink the displacement
bound so that every transported displacement has a radial margin. -/
theorem uniform {I : Type*} [Finite I] (C δ : I → I → ℝ) (r : I → ℝ)
    (hr : ∀ i, 0 < r i) (hδ : ∀ i j, 0 < δ i j) :
    ∃ M ε : ℝ, 0 < M ∧ 0 < ε ∧ ∀ i j, C i j ≤ M ∧ ε ≤ δ i j ∧ M * ε ≤ r j / 2 := by
  obtain ⟨B,hB⟩ := (finite_range (fun p : I × I => C p.1 p.2)).bddAbove
  let M := max B 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let u := fun p : I × I => min (δ p.1 p.2) ((r p.2 / 2) / M)
  have hu : ∀ x ∈ range u, (0:ℝ) < x := by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact lt_min (hδ i j) (div_pos (half_pos (hr j)) hM)
  obtain ⟨ε,hε,hl⟩ := (finite_range u).isCompact.exists_forall_le' continuousOn_id hu
  refine ⟨M,ε,hM,hε,?_⟩
  intro i j
  have ht : ε ≤ min (δ i j) ((r j / 2) / M) := hl _ (mem_range_self (i,j))
  refine ⟨le_trans (hB (show C i j ∈ range (fun p : I × I => C p.1 p.2) from
    ⟨(i,j),rfl⟩)) (le_max_left _ _), (le_min_iff.mp ht).1,?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hM).mp (le_min_iff.mp ht).2

/-- For first differences the base point is fixed. For centered
differences it is the midpoint of the two transported points. -/
theorem recenter (p : ℝ) {y z a b : E} {R M t : ℝ} (hy : y ∈ ball z R)
    (hM : 0 < M) (ht : M*t ≤ R/2)
    (ha : ‖a‖ ≤ M*t) (hb : ‖b‖ ≤ M*t) (hc : ‖a+b‖ ≤ M*t^2) :
    ∃ w k : E, w ∈ closedBall z (3*R/2) ∧ w+k = y+a ∧ (p=1 → w=y) ∧
      (p≠1 → w-k = y+b) ∧ ‖k‖ ≤ M*t ∧ ‖k‖ ≤ R ∧ ‖w-y‖ ≤ M*t^2 := by
  have hR := dist_nonneg.trans_lt (mem_ball.mp hy)
  have hR' : M*t ≤ R := by linarith
  by_cases hp : p = 1
  · refine ⟨y,a,mem_closedBall.mpr (by linarith [mem_ball.mp hy]),rfl,fun _ => rfl,
      fun hn => False.elim (hn hp),ha,ha.trans hR',?_⟩
    rw [sub_self,norm_zero]
    exact mul_nonneg hM.le (sq_nonneg _)
  let d := (2:ℝ)⁻¹ • (a+b)
  let k := (2:ℝ)⁻¹ • (a-b)
  have hd : ‖d‖ ≤ M*t := by
    unfold d
    rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith [norm_add_le a b]
  have hd' : ‖d‖ ≤ M*t^2 := by
    unfold d
    rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith [norm_nonneg (a+b)]
  have hk : ‖k‖ ≤ M*t := by
    unfold k
    rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith [norm_sub_le a b]
  refine ⟨y+d,k,?_,?_,fun he => False.elim (hp he),fun _ => ?_,hk,hk.trans hR',?_⟩
  · rw [mem_closedBall]
    have he : dist (y+d) y = ‖d‖ := by simp [dist_eq_norm]
    linarith [dist_triangle (y+d) y z,mem_ball.mp hy]
  · unfold d k
    module
  · unfold d k
    module
  · rwa [add_sub_cancel_left]

end StripTransport
end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
