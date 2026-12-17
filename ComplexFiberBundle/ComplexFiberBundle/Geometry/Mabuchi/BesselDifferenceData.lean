import Mathlib

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ComplexFiberBundle.Analysis.Elliptic.Bessel

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forward difference quotient, with the zero step interpreted as zero. -/
def D (v : E) (h : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  h⁻¹ * (f (x + h • v) - f x)

/-- Ordered coordinate differences with independent step sizes. -/
def diff (b : Module.Basis ι ℝ E) : List (ι × ℝ) → (E → ℝ) → E → ℝ
  | [], f => f
  | p :: l, f => D (b p.1) p.2 (diff b l f)

/-- Uniform L² estimates for all coordinate differences up to order k. -/
def BoundedDiff (b : Module.Basis ι ℝ E) [MeasurableSpace E]
    (μ : Measure E) (f : E → ℝ) (k : ℕ) (C : ℝ) : Prop :=
  ∀ l : List (ι × ℝ), l.length ≤ k → (∀ p ∈ l, |p.2| ≤ 1) →
    lpNorm (diff b l f) 2 μ ≤ C

end ComplexFiberBundle.Analysis.Elliptic.Bessel
end
