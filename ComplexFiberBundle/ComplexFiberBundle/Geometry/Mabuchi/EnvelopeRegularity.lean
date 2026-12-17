import ComplexFiberBundle.Geometry.Mabuchi.MixedStripRegularity
import ComplexFiberBundle.Geometry.Mabuchi.StripGrowth
import ComplexFiberBundle.Geometry.Mabuchi.StripConclusion
import ComplexFiberBundle.Geometry.Mabuchi.StripLipschitz

noncomputable section
open Filter Set Topology Metric
open scoped ContDiff NNReal
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open scoped Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}

variable [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

/-- The first growth estimate supplies the spatial and joint Lipschitz bounds
required in the second. Transfer the resulting second differences from a
finite atlas to the given chart. -/
theorem envelope_upper (hu : Endpoint Ω u) (hv : Endpoint Ω v) :
    ∀ c : Patch n Y, ∀ K : Set (Coord n), IsCompact K → K ⊆ c.dom →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ h : Coord n, ∀ t τ : ℝ, z+h ∈ K → z-h ∈ K →
        t+τ ∈ Icc (0:ℝ) 1 → t-τ ∈ Icc (0:ℝ) 1 →
        envelope Ω u v (t+τ) (c.param (z+h)) + envelope Ω u v (t-τ) (c.param (z-h)) -
          2 * envelope Ω u v t (c.param z) ≤ C * (τ^2 + ‖h‖^2) := by
  obtain ⟨m,c,z,r,hr,hd,hcov⟩ := finite_strip_charts n Y
  let N := barrierSlope u v
  have he (y : Y) : |u y - v y| + 2 ≤ N := barrierSlope_bound hu hv y
  have h₁ : ControlledPairEstimate Ω u v N c z r 1 :=
    strip_growth hu hv c z r hr hd hcov (N := N) (p := 1) (.inl rfl) (by norm_num)
  have hsp := strip_spatial_input hu hv he h₁
  have hL := strip_lipschitz_data hu hv c z r hr hd hcov hsp
  have h₂ : ControlledPairEstimate Ω u v N c z r 2 :=
    strip_growth hu hv c z r hr hd hcov (N := N) (p := 2) (.inr rfl) (fun _ => hL)
  have hup := strip_upper_input hu hv he h₂
  exact transfer_strip_upper (envelope Ω u v) c z r hr hd hcov (strip_bounded hu hv) hsp hup

/-- The derivative has one Lipschitz constant on the entire open time
interval times a chart ball with closure in the chart domain. -/
theorem envelope_regular (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (c : Patch n Y) (x : Coord n) {r : ℝ} (hr : 0 < r) (hd : closedBall x r ⊆ c.dom) :
    let U := localPath c (envelope Ω u v)
    let D := Ioo (0:ℝ) 1 ×ˢ ball x r
    DifferentiableOn ℝ U D ∧ ∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ U) D :=
  regular_of_strip_upper hu hv (envelope_upper hu hv) c x hr hd

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
