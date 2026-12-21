import NonlinearBKNMorphism.Geometry.Correspondence.PresentationDerivative
import NonlinearBKNMorphism.Geometry.ClassicalBundles.MatrixPrincipal

/-!
# Differential in the two identity charts

The derivative of the presentation in the exponential coordinates is the
differential of the original group equivalence after lifting the model space.
-/

noncomputable section
open scoped Manifold ContDiff Topology
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

attribute [local instance] MatrixModel.topology MatrixModel.atlas

namespace AnalyticPresentation

variable {R : ReductiveGroup} (p : R.AnalyticPresentation)

def lieEquiv : R.Lie ≃L[ℂ] p.G.model :=
  (MatrixModel.lower.{0} R).symm.trans (differential.{0} p)

theorem lieEquiv_apply (a : R.Lie) :
    p.lieEquiv a = differential.{0} p ((MatrixModel.lower.{0} R).symm a) := rfl

theorem chart_one : chartAt p.G.model (1 : p.G.carrier) 1 = 0 := by
  rw [p.chart,inv_mul_cancel,map_one,sub_self,map_zero]

theorem lieEquiv_deriv :
    HasFDerivAt (fun x : R.Lie => chartAt p.G.model (1 : p.G.carrier) (p.e (R.matrixExp x)))
      p.lieEquiv.toContinuousLinearMap 0 := by
  let c := MatrixModel.chart.{0} R 1
  let d := (MatrixModel.lower.{0} R).symm
  have hc : c 1 = 0 := by
    change d (R.matrixChart 1 1) = 0
    rw [R.matrixChart_self,map_zero]
  have hd : HasFDerivAt
      (chartAt p.G.model (p.e 1) ∘ p.e ∘ c.symm) (forwardD.{0} p 1) (c 1) :=
    (forward_holomorphic.{0} p 1).hasMFDerivAt.2.hasFDerivAt (by
      refine Filter.mem_of_superset Filter.univ_mem ?_
      intro z _
      exact ⟨z,rfl⟩)
  rw [map_one,hc,← map_zero d] at hd
  have he : (chartAt p.G.model (1 : p.G.carrier) ∘ p.e ∘ c.symm) ∘ d =
      fun x : R.Lie => chartAt p.G.model (1 : p.G.carrier) (p.e (R.matrixExp x)) := by
    funext x
    change chartAt p.G.model (1 : p.G.carrier)
      (p.e ((R.matrixChart 1).symm ((MatrixModel.lower.{0} R) (d x)))) = _
    rw [show (MatrixModel.lower.{0} R) (d x) = x from
      (MatrixModel.lower.{0} R).apply_symm_apply _,R.matrixChart_back,one_mul]
  rw [← he]
  exact hd.comp 0 d.toContinuousLinearMap.hasFDerivAt

end AnalyticPresentation
end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
