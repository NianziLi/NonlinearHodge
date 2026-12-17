import ComplexFiberBundle.Geometry.Mabuchi.LocalRoofData

noncomputable section
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff NNReal
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalRoof

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} {H f u v : E → ℝ} {x z : E} {r : ℝ}

/-- The local statements at a point of twice differentiability. -/
structure HessianLaw (A : E → E →L[ℝ] E →L[ℝ] ℝ) (H : E → ℝ)
    (x : E) (r : ℝ) (u v : E → ℝ) (z : E) : Prop where
  second : DifferentiableAt ℝ (fderiv ℝ (envelope A H x r)) z
  symm : ∀ a b, fderiv ℝ (fderiv ℝ (envelope A H x r)) z a b =
    fderiv ℝ (fderiv ℝ (envelope A H x r)) z b a
  nonneg : ∀ a, 0 ≤ 2 * A z a (Complex.I • a) +
    fderiv ℝ (fderiv ℝ (envelope A H x r)) z a a +
    fderiv ℝ (fderiv ℝ (envelope A H x r)) z (Complex.I • a) (Complex.I • a)
  degenerate : z ∈ ball x r → envelope A H x r z < min (u z) (v z) →
    ¬ Strict A (envelope A H x r) z
  left : z ∈ ball x r → envelope A H x r z = u z →
    ∀ a, fderiv ℝ (fderiv ℝ (envelope A H x r)) z a a ≤ fderiv ℝ (fderiv ℝ u) z a a
  right : z ∈ ball x r → envelope A H x r z = v z →
    ∀ a, fderiv ℝ (fderiv ℝ (envelope A H x r)) z a a ≤ fderiv ℝ (fderiv ℝ v) z a a

end ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
end
