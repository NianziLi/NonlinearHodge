import ComplexFiberBundle.Geometry.Mabuchi.BergmanRadius
import ComplexFiberBundle.Geometry.Mabuchi.BergmanRegularMax

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

/-- The local weight is extended by a fixed quadratic outside the chart. -/
def cutoff (R : ℝ) (N : ℕ) (F : Coord n → ℝ) (w : Coord n) : ℝ :=
  if ‖w‖ ≤ R + 2 then regularMax ((N:ℝ)^2 * F w, (N:ℝ)^4 * (radiusSq w - R^2))
  else (N:ℝ)^4 * (radiusSq w - R^2)

/-- Rescale the chart around each center before extending its weight. -/
def familyWeight (R : ℝ) (N : ℕ) (φ : ℝ × Coord n → ℝ) (p : ℝ × Coord n) :=
  cutoff R N (fun w => φ (p.1,p.2 + (N:ℝ)⁻¹ • w))

variable {R M ε : ℝ} {N : ℕ} {F G : Coord n → ℝ} {w : Coord n}

theorem cutoff_local (N : ℕ) (F : Coord n → ℝ) (hw : w ∈ closedBall 0 (R+2)) :
    cutoff R N F w = regularMax ((N:ℝ)^2 * F w, (N:ℝ)^4 * (radiusSq w-R^2)) := by
  rw [mem_closedBall,dist_zero_right] at hw
  simp [cutoff,hw]

theorem cutoff_ge (R : ℝ) (N : ℕ) (F : Coord n → ℝ) (w : Coord n) :
    (N:ℝ)^4 * (radiusSq w-R^2) ≤ cutoff R N F w := by
  unfold cutoff
  split
  · exact (le_max_right _ _).trans (regularMax_bound _ _).1
  · exact le_rfl

theorem cutoff_ge_fst (N : ℕ) (F : Coord n → ℝ) (hw : w ∈ closedBall 0 (R+2)) :
    (N:ℝ)^2 * F w ≤ cutoff R N F w := by
  rw [cutoff_local N F hw]
  exact (le_max_left _ _).trans (regularMax_bound _ _).1

theorem cutoff_eq_fst (hw : w ∈ closedBall 0 (R+2))
    (h : (N:ℝ)^4 * (radiusSq w-R^2) + 1 ≤ (N:ℝ)^2 * F w) :
    cutoff R N F w = (N:ℝ)^2 * F w := by
  rw [cutoff_local N F hw]
  exact regularMax_left h

theorem cutoff_eq_snd (h : (N:ℝ)^2 * F w + 1 ≤ (N:ℝ)^4 * (radiusSq w-R^2)) :
    cutoff R N F w = (N:ℝ)^4 * (radiusSq w-R^2) := by
  unfold cutoff
  split
  · exact regularMax_right h
  · exact rfl

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
