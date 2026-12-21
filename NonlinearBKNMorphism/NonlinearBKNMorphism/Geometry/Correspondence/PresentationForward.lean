import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AnalyticMatrixGroup
import NonlinearBKNMorphism.Geometry.Correspondence.MatrixModel

/-!
# From the exponential atlas to an analytic presentation

In a presentation chart the group equivalence is a translated
matrix-coordinate map followed by the fixed linear projection.
-/

noncomputable section
open scoped Manifold ContDiff
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

attribute [local instance] MatrixModel.topology MatrixModel.atlas
universe u

namespace AnalyticPresentation

variable {R : ReductiveGroup} (p : R.AnalyticPresentation)

theorem forward_continuous : Continuous p.e := by
  apply p.embedding.continuous_iff.mpr
  simpa only [Function.comp_def,MulEquiv.symm_apply_apply] using
    (show Continuous R.coord from R.embedding.continuous)

theorem forward_chart (g : R.Points) :
    Differentiable ℂ (chartAt p.G.model (p.e g) ∘ p.e ∘ (MatrixModel.chart.{u} R g).symm) := by
  let c := MatrixModel.chart.{u} R g
  have he : chartAt p.G.model (p.e g) ∘ p.e ∘ c.symm =
      p.P ∘ (fun t => R.ambientMul (R.coord g⁻¹) (R.coord (c.symm t)) - R.coord 1) := by
    funext t
    simp only [Function.comp_apply,p.chart,map_mul,map_inv,MulEquiv.symm_apply_apply,
      R.ambientMul_coord]
  rw [he]
  exact p.P.differentiable.comp
    (((R.ambientMul (R.coord g⁻¹)).differentiable.comp
      (MatrixModel.differentiable_back R g)).sub (differentiable_const _))

theorem forward_holomorphic :
    MDifferentiable 𝓘(ℂ,MatrixModel.Model.{u} R) 𝓘(ℂ,p.G.model) p.e := by
  intro g
  exact ⟨p.forward_continuous.continuousAt.continuousWithinAt,
    (forward_chart.{u} p g (MatrixModel.chart R g g)).differentiableWithinAt⟩

theorem forward_analytic :
    ContMDiff 𝓘(ℂ,MatrixModel.Model.{u} R) 𝓘(ℂ,p.G.model) ⊤ p.e := by
  intro g
  have ha := NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_analyticOnNhd
      isOpen_univ (forward_chart.{u} p g).differentiableOn
  exact contMDiffAt_iff.mpr ⟨p.forward_continuous.continuousAt,
    (ha (MatrixModel.chart R g g) (Set.mem_univ _)).contDiffAt.contDiffWithinAt⟩

end AnalyticPresentation
end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
