import ComplexFiberBundle.Geometry.Mabuchi.BesselTests

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Analysis.Elliptic.Bessel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (b : Module.Basis ι ℝ E)

/-- The second-order operator in a fixed real basis. -/
def second (P : ι → ι → E → ℝ) (Q : ι → E → ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∑ i, ((∑ j, P i j x * jet b [j,i] f x) + Q i x * jet b [i] f x)

/-- The square of the second-order operator with a second-order correction. -/
def fourth (P : ι → ι → E → ℝ) (Q : ι → E → ℝ)
    (R : ι → ι → E → ℝ) (S : ι → E → ℝ) (f : E → ℝ) (x : E) : ℝ :=
  second b P Q (second b P Q f) x + 2 * second b R S f x

end ComplexFiberBundle.Analysis.Elliptic.Bessel
end
