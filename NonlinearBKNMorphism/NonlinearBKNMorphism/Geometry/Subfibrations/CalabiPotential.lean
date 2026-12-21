import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Radial functions in the complete Kähler metric construction

The potential has a bounded logarithmic slope. The slower function ρ
is unbounded and its differential is controlled by the Levi form.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Calabi
open Filter
open scoped ContDiff Topology

/-- Exhaustion along the fibres, as a function of the squared norm. -/
def ρ (r : ℝ) := Real.log (1 + Real.log (1+r))

/-- The radial Kähler potential. -/
def φ (r : ℝ) := 2 * Real.log (1+r) - Real.log (1 + Real.log (1+r))

theorem one_add_log_pos {r : ℝ} (h : 0 ≤ r) : 0 < 1 + Real.log (1+r) :=
  add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (le_add_of_nonneg_right h))

theorem ρ_smooth {r : ℝ} (h : 0 ≤ r) : ContDiffAt ℝ ∞ ρ r := by
  have ht : ContDiffAt ℝ ∞ (fun t : ℝ => Real.log (1+t)) r :=
    (contDiffAt_const.add contDiffAt_id).log (ne_of_gt (by change 0 < (1:ℝ) + r; positivity))
  exact (contDiffAt_const.add ht).log (one_add_log_pos h).ne'

theorem φ_smooth {r : ℝ} (h : 0 ≤ r) : ContDiffAt ℝ ∞ φ r := by
  have ht : ContDiffAt ℝ ∞ (fun t : ℝ => Real.log (1+t)) r :=
    (contDiffAt_const.add contDiffAt_id).log (ne_of_gt (by change 0 < (1:ℝ) + r; positivity))
  exact (contDiffAt_const.mul ht).sub (ρ_smooth h)

theorem ρ_top : Tendsto ρ atTop atTop := by
  have ht : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
    tendsto_atTop_mono (fun t => le_add_of_nonneg_left zero_le_one) tendsto_id
  have h := Real.tendsto_log_atTop.comp ht
  exact h.comp h

end NonlinearBKNMorphism.Subfibrations.Calabi
