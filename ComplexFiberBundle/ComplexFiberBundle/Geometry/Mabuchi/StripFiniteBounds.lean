import ComplexFiberBundle.Geometry.Mabuchi.StripFactorBounds
import ComplexFiberBundle.Geometry.Mabuchi.StripExponent

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}

open Metric Real

variable {I : Type*} [Finite I]

theorem stripExponent_bounds_finite (hΩ : Kahler Ω)
    (c : I → Patch n Y) (z : I → Coord n) (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (hd : ∀ i, closedBall (z i) (8*r i) ⊆ (c i).dom)
    {β : I → Coord n → ℝ} (hβ : ∀ i, ContDiff ℝ ∞ (β i)) :
    ∃ M : ℝ, 1 < M ∧ ∀ i (p : ℝ), p=1 ∨ p=2 → ∀ (L : ℝ) (y : ℝ × Coord n),
      y ∈ Icc (0:ℝ) 1 ×ˢ closedBall (z i) (2*r i) →
      ∀ d : ℝ × Coord n, d ≠ 0 →
      let B := fun x => stripExponent Ω (c i) (β i) p L x d
      ContDiffAt ℝ ∞ B y ∧ ‖fderiv ℝ B y‖ ≤ M ∧ ∀ (s t : ℝ) (w : Coord n),
        fderiv ℝ (fderiv ℝ B) y (s,w) (s,w) +
          fderiv ℝ (fderiv ℝ B) y (t,Complex.I • w) (t,Complex.I • w) ≤
          M * ‖w‖^2 - 2 * (s^2 + t^2) := by
  have hs (i : I) : closedBall (z i) (2*r i) ⊆ (c i).dom :=
    (closedBall_subset_closedBall (by linarith [hr i])).trans (hd i)
  let power := fun b : Bool => if b then (1:ℝ) else 2
  choose A hA ha using fun j : I × Bool =>
    stripExponent_bounds hΩ (c j.1) (isCompact_closedBall _ _) (hs j.1) (hβ j.1) (power j.2)
  obtain ⟨B,hB⟩ := (finite_range A).bddAbove
  let M := max 2 B
  have hm (j : I × Bool) : A j ≤ M := (hB (mem_range_self j)).trans (le_max_right _ _)
  refine ⟨M,(by unfold M; exact lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_left _ _)),?_⟩
  intro i p hp
  have he : ∃ b, p = power b := hp.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
  obtain ⟨b,rfl⟩ := he
  intro L y hy d hd'
  have hjet := ha (i,b) L y hy d hd'
  refine ⟨hjet.1,hjet.2.1.trans (hm (i,b)),?_⟩
  intro s t w
  exact (hjet.2.2 s t w).trans (sub_le_sub
    (mul_le_mul_of_nonneg_right (hm (i,b)) (sq_nonneg ‖w‖)) le_rfl)

/-- Choose the weights simultaneously on the finite family. The value
comparison is independent of the selected cutoff height. -/
theorem strip_finite_bounds (hΩ : Kahler Ω)
    (c : I → Patch n Y) (z : I → Coord n) (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (hd : ∀ i, closedBall (z i) (8*r i) ⊆ (c i).dom) :
    ∃ C : ℝ, 1 < C ∧ ∀ D : ℝ, 0 < D → ∃ β : I → Coord n → ℝ,
      (∀ i, ContDiff ℝ ∞ (β i) ∧ (∀ w, 0 ≤ β i w ∧ β i w ≤ D) ∧
        (∀ w ∈ closedBall (z i) (3*r i/2), β i w = 0) ∧
        (∀ w, dist w (z i) = 2*r i → β i w = D)) ∧
      (∀ i (p : ℝ), p=1 ∨ p=2 → ∀ L : ℝ, 0 < L →
        ∀ x ∈ Icc (0:ℝ) 1 ×ˢ closedBall (z i) (2*r i), ∀ d : ℝ × Coord n,
        L*exp (β i x.2)*‖d‖^p/C ≤ stripFactor Ω (c i) (β i) p L x d ∧
        stripFactor Ω (c i) (β i) p L x d ≤ C*L*exp (β i x.2)*‖d‖^p) ∧
      ∃ M : ℝ, 1 < M ∧ ∀ i (p : ℝ), p=1 ∨ p=2 → ∀ (L : ℝ) (y : ℝ × Coord n),
        y ∈ Icc (0:ℝ) 1 ×ˢ closedBall (z i) (2*r i) →
        ∀ d : ℝ × Coord n, d ≠ 0 →
        let B := fun x => stripExponent Ω (c i) (β i) p L x d
        ContDiffAt ℝ ∞ B y ∧ ‖fderiv ℝ B y‖ ≤ M ∧ ∀ (s t : ℝ) (w : Coord n),
          fderiv ℝ (fderiv ℝ B) y (s,w) (s,w) +
            fderiv ℝ (fderiv ℝ B) y (t,Complex.I • w) (t,Complex.I • w) ≤
            M * ‖w‖^2 - 2 * (s^2 + t^2) := by
  obtain ⟨C,hC,hc⟩ := stripFactor_bounds_finite hΩ c z r hr hd
  refine ⟨C,hC,?_⟩
  intro D hD
  obtain ⟨β,hβ⟩ := strip_cutoff_finite z r hr hD
  exact ⟨β,hβ,fun i => hc i (β i),
    stripExponent_bounds_finite hΩ c z r hr hd (β := β) (fun i => (hβ i).1)⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
