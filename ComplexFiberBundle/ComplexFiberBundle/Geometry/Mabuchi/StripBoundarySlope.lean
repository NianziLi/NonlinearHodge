import ComplexFiberBundle.Geometry.Mabuchi.StripSlopeEstimate
import ComplexFiberBundle.Geometry.Mabuchi.StripLowerTest

noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open StripShift

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [CompactSpace Y] [T2Space Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ,Coord n) ∞ Y] {Ω : Forms n Y} {u v : Y → ℝ}

/-- The spatial oscillation of the difference between the strip envelope
and its initial potential vanishes at least linearly in the strip time. -/
theorem boundary_slope (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (c : Patch n Y) (x : Coord n) {r : ℝ} (hr : 0 < r)
    (hc : closedBall x (4*r) ⊆ c.dom) (L : ℝ)
    (hL : ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ closedBall x (4*r), ∀ w ∈ closedBall x (4*r),
      |envelope Ω u v t (c.param z) - envelope Ω u v t (c.param w)| ≤ L * ‖z - w‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ closedBall x (3*r),
      ∀ w ∈ closedBall x (3*r),
        |(envelope Ω u v t (c.param z) - u (c.param z)) -
          (envelope Ω u v t (c.param w) - u (c.param w))| ≤ C * t * ‖z - w‖ := by
  have hl : lower Ω u v c := fun _ hp _ hF => envelope_lower_test hu hv c hp hF
  refine boundary_estimate hu hv hl hr hc (L := max L 0) ?_ (le_max_right _ _)
  exact fun t ht z hz w hw => (hL t ht z hz w hw).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
