import ComplexFiberBundle.Geometry.Mabuchi.StripMetric
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y}

def stripFactor (Ω : Forms n Y) (c : Patch n Y) (β : Coord n → ℝ)
    (p L : ℝ) (y d : ℝ × Coord n) : ℝ :=
  L * Real.exp (β y.2 - y.1^2) * (Real.sqrt (stripMetric Ω c y.2 d.1 d.2)) ^ p

def stripExponent (Ω : Forms n Y) (c : Patch n Y) (β : Coord n → ℝ)
    (p L : ℝ) (y d : ℝ × Coord n) : ℝ :=
  Real.log L + β y.2 - y.1^2 + (p/2) * Real.log (stripMetric Ω c y.2 d.1 d.2)

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
