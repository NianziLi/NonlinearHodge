import ComplexFiberBundle.Geometry.Mabuchi.EndpointRigidity
import ComplexFiberBundle.Geometry.Mabuchi.GlobalScalarCurvature
noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
namespace ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison
open WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y]
  {Ω A B η : Forms n Y} {r : ℝ} {u v : Y → ℝ}

/-- Two integrated inequalities to arbitrary precision. The velocities
may be those of different smooth paths for different tolerances. -/
def SegmentTest (Ω P Q : Forms n Y) (p q : Y → ℝ) (r : ℝ) : Prop :=
  ∀ M : ℝ, (∀ y, |p y - q y| ≤ M) → ∀ δ : ℝ, 0 < δ →
    ∃ v w : Y → ℝ, Measurable v ∧ Measurable w ∧
      (∀ y, |v y| ≤ M + 1) ∧ (∀ y, |w y| ≤ M + 1) ∧
      (∀ y, v y ≤ 2 * (envelope Ω p q (1/2) y - p y)) ∧
      (∀ y, 2 * (q y - envelope Ω p q (1/2) y) ≤ w y) ∧
      ((∫ y, (r - globalScalar P y) * v y ∂kahlerVolume P) ≤
        (∫ y, (r - globalScalar Q y) * w y ∂kahlerVolume Q) + δ) ∧
      ((∫ y, w y ∂kahlerVolume Q) ≤ (∫ y, v y ∂kahlerVolume P) + δ)

theorem test_of_envelope (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (hK : (∫ y, (r - globalScalar A y) * startSpeed Ω u v y ∂kahlerVolume A) ≤
        (∫ y, (r - globalScalar B y) * finishSpeed Ω u v y ∂kahlerVolume B))
    (hE : (∫ y, finishSpeed Ω u v y ∂kahlerVolume B) ≤
        ∫ y, startSpeed Ω u v y ∂kahlerVolume A) :
    SegmentTest Ω A B u v r := by
  intro M hM δ hδ
  refine ⟨startSpeed Ω u v,finishSpeed Ω u v,start_measurable hu hv,
    finish_measurable hu hv,?_,?_,fun y => (midpoint_velocities hu hv y).1,
    fun y => (midpoint_velocities hu hv y).2,hK.trans (le_add_of_nonneg_right hδ.le),
    hE.trans (le_add_of_nonneg_right hδ.le)⟩
  · intro y
    obtain ⟨a,b,c,d⟩ := speeds_bound hu hv hM y
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro y
    obtain ⟨a,b,c,d⟩ := speeds_bound hu hv hM y
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison
end
