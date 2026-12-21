import NonlinearBKNMorphism.Geometry.Correspondence.PresentationForward

/-!
# Differential of the analytic presentation equivalence

The matrix embedding detects holomorphic maps into the exponential
atlas. Hence the inverse of every analytic presentation is holomorphic
as well. The two complex differentials are inverse at every point.
-/

noncomputable section
open scoped Manifold ContDiff
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

attribute [local instance] MatrixModel.topology MatrixModel.atlas
universe u

namespace AnalyticPresentation

variable {R : ReductiveGroup} (p : R.AnalyticPresentation)


theorem backward_continuous : Continuous p.e.symm :=
  R.embedding.continuous_iff.mpr p.embedding.continuous

theorem backward_holomorphic :
    MDifferentiable 𝓘(ℂ,p.G.model) 𝓘(ℂ,MatrixModel.Model.{u} R) p.e.symm := by
  intro x
  refine ⟨p.backward_continuous.continuousAt.continuousWithinAt,?_⟩
  let c := chartAt p.G.model x
  let f : p.G.model → R.MatrixCarrier := p.e.symm ∘ c.symm
  have hx : x ∈ c.source := mem_chart_source _ _
  have hy : f (c x) ∈ (R.matrixChart (p.e.symm x)).source := by
    change p.e.symm (c.symm (c x)) ∈ _
    rw [c.left_inv hx]
    exact R.matrixChart_mem _
  have hm : MDifferentiableAt 𝓘(ℂ,p.G.model) 𝓘(ℂ,p.G.model) c.symm (c x) :=
    (mdifferentiable_chart x).symm.mdifferentiableAt (c.map_source hx)
  have h : DifferentiableAt ℂ (R.embed ∘ f) (c x) :=
    ((p.analytic.mdifferentiable (by simp) _).comp _ hm).differentiableAt
  have hd := R.chart_differentiableAt (p.e.symm x) (p := f) hy h
  exact ((MatrixModel.lower.{u} R).symm.differentiableAt.comp _ hd).differentiableWithinAt

abbrev forwardD (x : R.Points) : MatrixModel.Model.{u} R →L[ℂ] p.G.model :=
  mfderiv 𝓘(ℂ,MatrixModel.Model.{u} R) 𝓘(ℂ,p.G.model) p.e x

abbrev backwardD (y : p.G.carrier) : p.G.model →L[ℂ] MatrixModel.Model.{u} R :=
  mfderiv 𝓘(ℂ,p.G.model) 𝓘(ℂ,MatrixModel.Model.{u} R) p.e.symm y

theorem backward_forwardD (x : R.Points) (v : MatrixModel.Model.{u} R) :
    p.backwardD (p.e x) (p.forwardD x v) = v := by
  have h := mfderiv_comp x (backward_holomorphic.{u} p (p.e x)) (forward_holomorphic.{u} p x)
  rw [show p.e.symm ∘ p.e = id by funext y; exact p.e.symm_apply_apply y,mfderiv_id] at h
  exact DFunLike.congr_fun h.symm v

theorem forward_backwardD (y : p.G.carrier) (v : p.G.model) :
    forwardD.{u} p (p.e.symm y) (backwardD.{u} p y v) = v := by
  have h := mfderiv_comp y (forward_holomorphic.{u} p (p.e.symm y)) (backward_holomorphic.{u} p y)
  rw [show p.e ∘ p.e.symm = id by funext x; exact p.e.apply_symm_apply x,mfderiv_id] at h
  exact DFunLike.congr_fun h.symm v

theorem backward_forwardD_one (v : MatrixModel.Model.{u} R) :
    p.backwardD 1 (p.forwardD 1 v) = v := by
  simpa only [map_one] using p.backward_forwardD 1 v

theorem forward_backwardD_one (v : p.G.model) :
    forwardD.{u} p 1 (backwardD.{u} p 1 v) = v := by
  simpa only [map_one] using forward_backwardD.{u} p 1 v

def differential : MatrixModel.Model.{u} R ≃L[ℂ] p.G.model :=
  { forwardD.{u} p 1 with
    invFun := backwardD.{u} p 1
    left_inv := backward_forwardD_one.{u} p
    right_inv := forward_backwardD_one.{u} p
    continuous_toFun := (forwardD.{u} p 1).continuous
    continuous_invFun := (backwardD.{u} p 1).continuous }

end AnalyticPresentation
end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
