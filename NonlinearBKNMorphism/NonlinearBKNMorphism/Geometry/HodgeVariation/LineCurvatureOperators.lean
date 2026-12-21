import NonlinearBKNMorphism.Geometry.Energy.GlobalBeltramiPairing

noncomputable section
open Filter
open scoped ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing

namespace ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature

/-- Coefficient of the (1,0) derivative of a real potential. -/
def del (f : ℂ → ℝ) (z : ℂ) : ℂ := conj (delBar (fun w => (f w : ℂ)) z)

/-- Mixed derivative with the normalization ∂̄∂ on scalar coefficients. -/
def lap (f : ℂ → ℝ) := delBar (del f)

theorem del_congr {f g : ℂ → ℝ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    del f z = del g z := by
  have he : (fun w => (f w : ℂ)) =ᶠ[𝓝 z] (fun w => (g w : ℂ)) :=
    h.mono fun _ hx => congrArg Complex.ofReal hx
  unfold del delBar
  rw [he.fderiv_eq]

theorem lap_congr {f g : ℂ → ℝ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    lap f z = lap g z := by
  have he : del f =ᶠ[𝓝 z] del g := h.eventuallyEq_nhds.mono fun _ hx => del_congr hx
  unfold lap delBar
  rw [he.fderiv_eq]

end ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature
