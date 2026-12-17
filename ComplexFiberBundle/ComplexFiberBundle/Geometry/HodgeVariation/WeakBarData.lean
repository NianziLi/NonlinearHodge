import ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault

def WeakBar (U : Set ℂ) (u f : ℂ → ℂ) : Prop :=
  ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∫ z, u z * dbar φ z + f z * φ z) = 0

def diffC (v : ℂ) (h : ℝ) (u : ℂ → ℂ) (x : ℂ) : ℂ :=
  h⁻¹ • (u (x + h • v) - u x)

end ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
