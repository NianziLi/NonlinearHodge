import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Transfer of real smoothness from complex Euclidean coordinates -/

noncomputable section

open scoped ContDiff

namespace NonlinearHodge.PaperGeometry.MultiComplexRegularity

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]

/-- A finite-dimensional complex normed source can be replaced by the complex
Euclidean space of the same dimension in an open-set regularity theorem. -/
theorem of_euclidean_model [FiniteDimensional ℂ E]
    (model : ∀ (n : ℕ) (g : EuclideanSpace ℂ (Fin n) → F)
      (V : Set (EuclideanSpace ℂ (Fin n))), IsOpen V →
      DifferentiableOn ℂ g V → ContDiffOn ℝ ∞ g V)
    {f : E → F} {U : Set E} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ ∞ f U := by
  let n := Module.finrank ℂ E
  let e : E ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (LinearEquiv.ofFinrankEq E _ (by simp [n])).toContinuousLinearEquiv
  let V := e.symm ⁻¹' U
  have hV : IsOpen V := hU.preimage e.symm.continuous
  have hg : DifferentiableOn ℂ (f ∘ e.symm) V :=
    hf.comp e.symm.differentiable.differentiableOn (fun _ hx => hx)
  have he : ContDiffOn ℝ ∞ (e : E → EuclideanSpace ℂ (Fin n)) U :=
    (e.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffOn
  have hm : Set.MapsTo e U V := fun x hx => by
    simpa only [V, Set.mem_preimage, e.symm_apply_apply] using hx
  simpa only [Function.comp_assoc, e.symm_comp_self, Function.comp_id] using
    (model n _ V hV hg).comp he hm

end NonlinearHodge.PaperGeometry.MultiComplexRegularity
