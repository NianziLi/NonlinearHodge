import ComplexFiberBundle.Geometry.Mabuchi.NormalizedMabuchiPullback
import Mathlib

noncomputable section
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ComplexConjugate
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

/-- The squared Euclidean radius, independent of the ambient supremum norm. -/
def radiusSq (z : Coord n) : ℝ := ∑ j, ‖z j‖ ^ 2

/-- The open Euclidean ball in complex coordinate space. -/
def disk (n : ℕ) (r : ℝ) := {w : Coord n | radiusSq w < r^2}

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
