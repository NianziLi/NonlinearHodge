import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexJacobian
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Holomorphic vector fields along an immersion

The Jacobian has a local holomorphic left inverse near a point of
injectivity. This detects complex differentiability of related fields
without any prior continuity assumption on the source field.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Immersed

open Filter NonlinearHodge.PaperGeometry.MultiComplexRegularity
open scoped Topology ContDiff

/-- Holomorphicity of a related vector field at a point where the complex
differential is injective. -/
theorem holomorphic_along {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    {p : E} {f : E → G} {a : E → E} {b : G → G}
    (hf : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x)
    (hi : Function.Injective (fderiv ℂ f p))
    (h : ∀ᶠ x in 𝓝 p, fderiv ℂ f x (a x) = b (f x))
    (hb : DifferentiableAt ℂ b (f p)) : DifferentiableAt ℂ a p := by
  let _ := FiniteDimensional.completeSpace ℂ E
  let _ := FiniteDimensional.completeSpace ℂ G
  obtain ⟨L,hL⟩ := (fderiv ℂ f p).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let l := L.toContinuousLinearMap
  let M (x : E) := l.comp (fderiv ℂ f x)
  have hM : DifferentiableAt ℂ M p :=
    (differentiableAt_const l).clm_comp (differentiableAt_jacobian hf)
  have inv : (M p).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℂ E, ContinuousLinearMap.ext fun v => ?_⟩
    exact (LinearMap.congr_fun hL v).symm
  have hiM : DifferentiableAt ℂ (fun x => (M x).inverse) p :=
    (inv.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero |>.comp p hM
  apply (hiM.clm_apply (l.differentiableAt.comp p (hb.comp p hf.self_of_nhds))).congr_of_eventuallyEq
  filter_upwards [h,hM.continuousAt.eventually inv.eventually_nhds] with x hx hx'
  exact (hx'.inverse_apply_eq.mpr (congrArg l hx).symm).symm

end NonlinearBKNMorphism.Graphs.Immersed
