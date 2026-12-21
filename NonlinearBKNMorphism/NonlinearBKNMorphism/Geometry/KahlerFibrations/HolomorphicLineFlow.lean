import NonlinearBKNMorphism.Geometry.KahlerFibrations.ChernMetricWithUnitaryLifts
noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

/-- A smooth real one-parameter group of biholomorphisms written in
holomorphic charts, with the coordinate coefficients of its generator. -/
structure HolFlow (n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [MeasurableSpace Y] where
  φ : ℝ → Bihol n Y
  W : Patch n Y → Coord n → Coord n
  hol : ∀ c, ContDiffOn ℂ ∞ (W c) c.dom
  zero : ∀ y, (φ 0).e y = y
  add : ∀ t u y, (φ (t+u)).e y = (φ t).e ((φ u).e y)
  continuous : Continuous (fun p : ℝ × Y => (φ p.1).e p.2)
  smooth : ∀ (c d : Patch n Y) (t : ℝ) (x : Coord n), x ∈ c.dom →
    (φ t).e (c.param x) ∈ chartSet d →
    ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => reader d ((φ p.1).e (c.param p.2))) (t,x)
  velocity : ∀ (d : Patch n Y) (t : ℝ) (y : Y), (φ t).e y ∈ chartSet d →
    HasDerivAt (fun s => reader d ((φ s).e y)) (W d (reader d ((φ t).e y))) t

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

theorem HolFlow.continuous_curve (F : HolFlow n Y) (y : Y) :
    Continuous (fun t => (F.φ t).e y) :=
  F.continuous.comp (continuous_id.prodMk continuous_const)

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
