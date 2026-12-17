import ComplexFiberBundle.Geometry.Mabuchi.WeakEnvelope

noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u : Y → ℝ}

/-- Strict positivity in every nonzero space-time complex direction. -/
def StrictMixed (Ω : Forms n Y) (c : Patch n Y) (F : ℝ × Coord n → ℝ) (p : ℝ × Coord n) : Prop :=
  ∀ (r s : ℝ) (w : Coord n), (r ≠ 0 ∨ s ≠ 0 ∨ w ≠ 0) →
    0 < 2 * Ω c p.2 w (Complex.I • w) +
      fderiv ℝ (fderiv ℝ F) p (r,w) (r,w) +
      fderiv ℝ (fderiv ℝ F) p (s,Complex.I • w) (s,Complex.I • w)

theorem StrictMixed.mixed {c : Patch n Y} {F : ℝ × Coord n → ℝ} {p : ℝ × Coord n}
    (h : StrictMixed Ω c F p) : Mixed Ω c F p := by
  intro r s w
  by_cases hne : r ≠ 0 ∨ s ≠ 0 ∨ w ≠ 0
  · exact (h r s w hne).le
  push Not at hne
  obtain ⟨rfl,rfl,rfl⟩ := hne
  simp [show ((0:ℝ),(0:Coord n)) = 0 from rfl]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
