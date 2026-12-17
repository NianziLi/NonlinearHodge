import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeMixedAE
import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeRegularity
import ComplexFiberBundle.Geometry.Mabuchi.StripLocalApproximation

noncomputable section
open Filter Set Topology Metric
open scoped ContDiff NNReal
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open MeasureTheory
open scoped Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [CompactSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}

variable [BorelSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

theorem envelope_local_approximation
    (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (c : Patch n Y) (x : Coord n) {r : ℝ} (hr : 0 < r) (hd : closedBall x r ⊆ c.dom) :
    let f := localPath c (envelope Ω u v)
    let D := ball x (r/2)
    (∀ p ∈ Icc (0:ℝ) 1 ×ˢ D,
      HasFDerivWithinAt f (stripD f p) (Icc (0:ℝ) 1 ×ˢ (univ : Set (Coord n))) p) ∧
    (∀ t, endTime t → ∀ z ∈ D, ContDiffAt ℝ ∞ (fun w => f (t,w)) z) ∧
    ∃ F, (∀ j, ContDiff ℝ ∞ (F j)) ∧ LocalApproximation (Ω c) f D F := by
  intro f D
  have hs : ball x r ⊆ c.dom := ball_subset_closedBall.trans hd
  have hD : D ⊆ ball x r := ball_subset_ball (half_lt_self hr).le
  obtain ⟨h₁,L,h₂⟩ := envelope_regular hu hv c x hr hd
  have hc : ∀ z ∈ ball x r, ContinuousOn (fun t => f (t,z)) (Icc (0:ℝ) 1) :=
    fun z _ => envelope_time_continuous hu hv (c.param z)
  have he : ∀ t, endTime t → ContDiffOn ℝ ∞ (fun z => f (t,z)) (ball x r) :=
    fun t ht z hz => (envelope_end_smooth hu hv c t ht z (hs hz)).contDiffWithinAt
  have hA := ((hu.base.1 c).1.continuousOn).mono hs
  have hm := envelope_mixed_ae (Measure.addHaar : Measure (StripPoint n)) hu hv c hs h₁ h₂
  refine ⟨fun p hp => (stripD_boundary h₁ h₂ hc).1 p ⟨hp.1,hD hp.2⟩,
    fun t ht z hz => envelope_end_smooth hu hv c t ht z (hs (hD hz)),?_⟩
  exact strip_local_approximation (Measure.addHaar : Measure (StripPoint n)) hr hA h₁ h₂ hc he hm

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
