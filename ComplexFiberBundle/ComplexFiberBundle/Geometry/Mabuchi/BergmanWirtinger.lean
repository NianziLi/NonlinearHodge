import ComplexFiberBundle.Geometry.Mabuchi.NormalizedMabuchiPullback
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Ring

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000

variable {n : ℕ}

/-- Real coordinate direction of the jth complex variable. -/
def axis (j : Fin n) : Coord n := Pi.single j 1

def dz (j : Fin n) (u : Coord n → ℂ) (z : Coord n) : ℂ :=
  (fderiv ℝ u z (axis j) - Complex.I * fderiv ℝ u z (Complex.I • axis j)) / 2

def bar (j : Fin n) (u : Coord n → ℂ) (z : Coord n) : ℂ :=
  (fderiv ℝ u z (axis j) + Complex.I * fderiv ℝ u z (Complex.I • axis j)) / 2

def weight (φ : Coord n → ℝ) (z : Coord n) : ℝ := Real.exp (-φ z)

def adj (φ : Coord n → ℝ) (j : Fin n) (u : Coord n → ℂ) (z : Coord n) : ℂ :=
  -dz j u z + dz j (fun w => (φ w : ℂ)) z * u z

def laplacian (φ : Coord n → ℝ) (g : Coord n → ℂ) (z : Coord n) : ℂ :=
  ∑ j : Fin n, adj φ j (bar j g) z

def hessian (φ : Coord n → ℝ) (j l : Fin n) : Coord n → ℂ :=
  dz j (bar l (fun z => (φ z : ℂ)))

theorem weight_pos (φ : Coord n → ℝ) (z : Coord n) : 0 < weight φ z :=
  Real.exp_pos _

@[simp] theorem axis_apply (j k : Fin n) :
    axis j k = if k = j then 1 else 0 := by
  simp [axis,Pi.single_apply]


end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
