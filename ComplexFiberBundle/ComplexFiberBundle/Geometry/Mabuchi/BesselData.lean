import Mathlib

noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal
namespace ComplexFiberBundle.Analysis.Elliptic.Bessel

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (b : Module.Basis ι ℝ E)

/-- Ordered coordinate derivatives in the given real basis. -/
def jet : List ι → (E → ℝ) → E → ℝ
  | [], f => f
  | i :: l, f => fun x => fderiv ℝ (jet l f) x (b i)

def lap (f : E → ℝ) (x : E) : ℝ := ∑ i, jet b [i,i] f x

def shift (f : E → ℝ) : E → ℝ := f - lap b f

def op (f : E → ℝ) : E → ℝ := shift b (shift b f)

/-- Smooth compactly supported real tests. -/
def Test (f : E → ℝ) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f

end ComplexFiberBundle.Analysis.Elliptic.Bessel
