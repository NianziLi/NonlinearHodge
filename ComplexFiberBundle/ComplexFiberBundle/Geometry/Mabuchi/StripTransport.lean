import ComplexFiberBundle.Geometry.Mabuchi.StripRecentering
import ComplexFiberBundle.Geometry.Mabuchi.StripCharts

noncomputable section
open Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [T2Space Y]

/-- Transfer one-sided or centered chart increments to a covering
patch, with constants common to every pair of patches. -/
theorem chart_transport {I : Type*} [Finite I] (c : I → Patch n Y)
    (z : I → Coord n) (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (hd : ∀ i, closedBall (z i) (8*r i) ⊆ (c i).dom)
    (hcover : ∀ y, ∃ i, y ∈ (c i).param '' ball (z i) (r i)) :
    ∃ M ε : ℝ, 0 < M ∧ 0 < ε ∧ ∀ (p : ℝ) i,
      ∀ x ∈ closedBall (z i) (2*r i), ∀ h : Coord n, ‖h‖ ≤ ε →
      ∃ j, ∃ y w k : Coord n, y ∈ ball (z j) (r j) ∧ w ∈ closedBall (z j) (3*r j/2) ∧
        (c j).param y = (c i).param x ∧
        (c j).param (w+k) = (c i).param (x+h) ∧
        (p=1 → w=y) ∧ (p≠1 → (c j).param (w-k) = (c i).param (x-h)) ∧
        ‖k‖ ≤ M*‖h‖ ∧ ‖k‖ ≤ r j ∧ ‖w-y‖ ≤ M*‖h‖^2 := by
  have h₂ (i : I) : closedBall (z i) (2*r i) ⊆ (c i).dom :=
    (closedBall_subset_closedBall (by linarith [hr i])).trans (hd i)
  have h₁ (i : I) : closedBall (z i) (r i) ⊆ (c i).dom :=
    (closedBall_subset_closedBall (by linarith [hr i])).trans (hd i)
  choose C δ _hC hδ H using fun i j => chart_centered_estimates (c i) (c j)
    (isCompact_closedBall _ _) (isCompact_closedBall _ _) (h₂ i) (h₁ j)
  obtain ⟨M,ε,hM,hε,hbound⟩ := StripTransport.uniform C δ r hr hδ
  refine ⟨M,ε,hM,hε,?_⟩
  intro p i x hx h hh
  obtain ⟨j,y,hy,he⟩ := hcover ((c i).param x)
  obtain ⟨hC,hsmall,hmargin⟩ := hbound i j
  obtain ⟨a,_,ha,ha',b,_,hb,hb',hc⟩ :=
    H i j x hx y (ball_subset_closedBall hy) he.symm h (hh.trans hsmall)
  have hm := mul_le_mul_of_nonneg_right hC (norm_nonneg h)
  obtain ⟨w,k,hw,hplus,hfix,hminus,hk,hk',hdist⟩ :=
    StripTransport.recenter p hy hM ((mul_le_mul_of_nonneg_left hh hM.le).trans hmargin)
      (ha'.trans hm) (hb'.trans hm)
      (hc.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _)))
  exact ⟨j,y,w,k,hy,hw,he,(congrArg (c j).param hplus).trans ha,hfix,
    fun hp => (congrArg (c j).param (hminus hp)).trans hb,hk,hk',hdist⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
