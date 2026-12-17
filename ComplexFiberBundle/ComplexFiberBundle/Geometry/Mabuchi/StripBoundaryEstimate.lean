import ComplexFiberBundle.Geometry.Mabuchi.StripBoundaryInterior
import ComplexFiberBundle.Geometry.Mabuchi.StripBoundarySlope
import ComplexFiberBundle.Geometry.Mabuchi.StripLowerTest
import ComplexFiberBundle.Geometry.Mabuchi.StripMaximum

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}

variable [CompactSpace Y] [T2Space Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

open Boundary

/-- Space-time second differences along every segment with one endpoint
on a temporal face of the closed strip. The estimate also covers
segments with both endpoints on the same face. -/
theorem strip_boundary (hu : Endpoint Ω u) (hv : Endpoint Ω v) (c : Patch n Y)
    (x : Coord n) {r : ℝ} (hr : 0 < r) (hc : closedBall x (4*r) ⊆ c.dom)
    (L : ℝ) (hL : ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ closedBall x (4*r), ∀ w ∈ closedBall x (4*r),
      |envelope Ω u v t (c.param z) - envelope Ω u v t (c.param w)| ≤ L * ‖z - w‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedBall x (2*r), ∀ h : Coord n, ∀ t τ : ℝ,
      z+h ∈ closedBall x (2*r) → z-h ∈ closedBall x (2*r) →
      t+τ ∈ Icc (0:ℝ) 1 → t-τ ∈ Icc (0:ℝ) 1 →
      (t+τ = 0 ∨ t-τ = 0 ∨ t+τ = 1 ∨ t-τ = 1) →
      envelope Ω u v (t+τ) (c.param (z+h)) + envelope Ω u v (t-τ) (c.param (z-h)) -
        2*envelope Ω u v t (c.param z) ≤ C*(τ^2 + ‖h‖^2) := by
  have hrL : ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ closedBall x (4*r), ∀ w ∈ closedBall x (4*r),
      |envelope Ω v u t (c.param z) - envelope Ω v u t (c.param w)| ≤ L * ‖z - w‖ := by
    intro t ht
    have h := hL (1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    simpa only [envelope_reverse Ω v u] using h
  obtain ⟨P,hP,hp⟩ := boundary_slope hu hv c x hr hc L hL
  obtain ⟨Q,hQ,hq⟩ := boundary_slope hv hu c x hr hc L hrL
  have low {a b : Y → ℝ} (ha : Endpoint Ω a) (hb : Endpoint Ω b) :
      NoTouch Ω c (localPath c (envelope Ω a b)) :=
    fun _ hz _ h₀ h₁ => envelope_lower_test ha hb c hz h₀ h₁
  obtain ⟨A,hA,ha⟩ := initial_estimate hu hv c x hr hc hP.le hp
    (envelope_joint_lowerSemicontinuous hu hv c) (low hu hv)
  obtain ⟨B,_,hb⟩ := initial_estimate hv hu c x hr hc hQ.le hq
    (envelope_joint_lowerSemicontinuous hv hu c) (low hv hu)
  refine ⟨max A B,hA.trans (le_max_left _ _),fun z hz h t τ hp hm ht ht' hface => ?_⟩
  have hp' : z + -h ∈ closedBall x (2*r) := by simpa only [sub_eq_add_neg] using hm
  have hm' : z - -h ∈ closedBall x (2*r) := by simpa only [sub_neg_eq_add] using hp
  rcases hface with he|he|he|he
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left A B) (by positivity))
    have e := ha z hz (-h) hp' hm' (t-τ) ht'
    rw [show (t-τ)/2 = t by linarith,norm_neg,sub_neg_eq_add,← sub_eq_add_neg] at e
    rw [he]
    have hsq : t^2 = τ^2 := by rw [show t = -τ by linarith]; ring
    rw [hsq] at e
    linarith
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left A B) (by positivity))
    have e := ha z hz h hp hm (t+τ) ht
    rw [show (t+τ)/2 = t by linarith] at e
    rw [he]
    rw [show t^2 = τ^2 by rw [show t = τ by linarith]] at e
    exact e
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right A B) (by positivity))
    have e := hb z hz (-h) hp' hm' (1-(t-τ))
      ⟨sub_nonneg.mpr ht'.2,sub_le_self _ ht'.1⟩
    rw [show (1-(t-τ))/2 = 1-t by linarith,envelope_reverse Ω u v,
      envelope_reverse Ω u v,← envelope_reverse Ω v u 0,sub_zero,norm_neg,sub_neg_eq_add,
      ← sub_eq_add_neg,show 1-t = τ by linarith] at e
    rw [he]
    linarith
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right A B) (by positivity))
    have e := hb z hz h hp hm (1-(t+τ))
      ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    rw [show (1-(t+τ))/2 = 1-t by linarith,envelope_reverse Ω u v,
      envelope_reverse Ω u v,← envelope_reverse Ω v u 0,sub_zero,
      show 1-t = -τ by linarith,neg_sq] at e
    rwa [he]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
