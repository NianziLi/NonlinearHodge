import NonlinearBKNMorphism.Geometry.HarmonicMetric.EllipticMultipliers
import NonlinearBKNMorphism.Geometry.Mabuchi.NormalizedMabuchiPullback

/-!
# Descent equations for vector fields on an elliptic ruling
-/

noncomputable section
open Complex
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace NonlinearBKNMorphism.Polarized.Jumping.Lattice

/-- In the finite and reciprocal fiber coordinates, respectively. -/
structure FieldLaw (u : ℂ) (F : Bool → ℂ → ℂ → Coord 2) : Prop where
  base : ∀ i w, Differentiable ℂ (fun z => F i z w)
  fiber : ∀ i z, Differentiable ℂ (fun w => F i z w)
  one : ∀ z w, F false (z + 1) (u * w) = ![F false z w 0,u * F false z w 1]
  reciprocal : ∀ z w, F true (z + 1) (u⁻¹ * w) = ![F true z w 0,u⁻¹ * F true z w 1]
  imag : ∀ i z w, F i (z + I) w = F i z w
  change : ∀ z w, w ≠ 0 → F true z (w⁻¹) = ![F false z w 0,-F false z w 1 / w^2]

end NonlinearBKNMorphism.Polarized.Jumping.Lattice

