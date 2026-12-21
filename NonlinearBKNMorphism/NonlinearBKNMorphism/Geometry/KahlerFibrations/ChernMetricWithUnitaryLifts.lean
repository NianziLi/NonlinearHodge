import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.ChernMetricRescale
import NonlinearBKNMorphism.Geometry.KahlerFibrations.ChernUnitCircleBundle
import NonlinearBKNMorphism.Geometry.KahlerFibrations.ExactRealPotential

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]
  {ι : Type*}

variable {H : LineAtlas n Y ι} {om : Forms n Y}

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

/-- Every Kähler representative of the real first Chern class admits
a smooth Hermitian metric of that curvature. In particular the assertion
applies to a polarized cscK manifold. -/
theorem chern_metric (ho : Kahler om) (hH : InChernClass H om) :
    ∃ f, Metric H f ∧ ChernEquals H om f := by
  obtain ⟨g,a,hg,ha,he⟩ := hH
  obtain ⟨u,hu,hd⟩ := exactRealPotential ho ha (curvature_defect_type ho hg he)
  exact ⟨fun i => g i + u,metric_from_potential hg he hu hd⟩

/-- A polarized isometry has a unitary holomorphic lift preserving the
normalized real Chern connection. The conclusion includes the complex-linear
fiber maps in all frames and the induced map on the glued unit circle. -/
theorem chernMetricWithUnitaryLifts (ho : Kahler om) (hH : InChernClass H om) :
    ∃ f, ∃ hf : Metric H f, ChernEquals H om f ∧ NormalizedConnection H om f ∧
      ∀ k : Bihol n Y, Stabilizes H om k → ∃ L, ∃ hL : UnitaryLift H f k L,
        (∀ (y : Y) (z : fiber H y), normSq H f (k.e y) (liftAt hL.1 y z) = normSq H f y z ∧
          ∀ (i : FrameAt H y) (j : FrameAt H (k.e y)),
            fiberChart j (liftAt hL.1 y z) = L i j y * fiberChart i z) ∧
        (∀ p, (liftCircle hf hL p).1 = k.e p.1) ∧
        ∀ (c : Patch n Y) (x : Coord n), x ∈ c.dom → ∀ (i : FrameAt H (c.param x))
          (j : FrameAt H (k.e (c.param x))),
          ∃ b : Coord n → ℝ, ContDiffAt ℝ ∞ b x ∧
            (∀ t, liftCircle hf hL ⟨c.param x,inCircle hf i t⟩ =
              ⟨k.e (c.param x),inCircle hf j (t + b x)⟩) ∧
            ∀ v s, connection (f j ∘ (move k c).param) x v (s + fderiv ℝ b x v) =
              connection (f i ∘ c.param) x v s := by
  obtain ⟨f,hf,he⟩ := chern_metric ho hH
  refine ⟨f,hf,he,circle_connection hf he,fun k hk => ?_⟩
  obtain ⟨L,hL⟩ := isometric_lift ho hf he hk
  exact ⟨L,hL,fun _ z => ⟨liftAt_isometry hf hL z,fun i j => liftAt_coord hL.1 i j z⟩,
    liftCircle_base hf hL,circle_in_angles hf hL⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
