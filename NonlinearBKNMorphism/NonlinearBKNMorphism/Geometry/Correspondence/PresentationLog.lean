import NonlinearBKNMorphism.Geometry.Correspondence.PresentationLieEquiv
import NonlinearBKNMorphism.Geometry.Correspondence.PresentationSmooth
import NonlinearBKNMorphism.Geometry.Correspondence.RightLog

/-!
# Transport of the right logarithmic differential

The presentation equivalence reads the matrix exponential in a
holomorphic unit chart. Differentiating this coordinate change
transports the antilinear derivative by its differential at one.
-/

noncomputable section
open Filter Set NonlinearHodge.PaperGeometry
open NonlinearBKNMorphism.Dolbeault NonlinearBKNMorphism.Subfibrations
open scoped Topology ContDiff Manifold
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

attribute [local instance] MatrixModel.topology MatrixModel.atlas MatrixModel.liftedManifold

namespace AnalyticPresentation

local instance (Y : ComplexManifold.{0}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance (Y : ComplexManifold.{0}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model

variable {R : ReductiveGroup} (p : R.AnalyticPresentation)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {x : E}

local notation "𝓔" => 𝓘(ℝ,E)
local notation "𝓗" => 𝓘(ℝ,p.G.model)
local notation "C" => chartAt p.G.model (1 : p.G.carrier)

/-- The analytic presentation on the original exponential atlas. -/
def fromMatrix (g : R.MatrixCarrier) : p.G.carrier := p.e (MatrixModel.up R g)

theorem fromMatrix_smooth : ContMDiff 𝓘(ℝ,R.Lie) 𝓗 ∞ p.fromMatrix :=
  (forward_smooth.{0} p).comp
    (smooth_of_complex (holomorphic_smooth (MatrixModel.up_holomorphic.{0} R)))

theorem fromMatrix_one : p.fromMatrix 1 = 1 := map_one p.e

theorem fromMatrix_right_log {g : E → R.MatrixCarrier}
    (hg : ContMDiffAt 𝓔 𝓘(ℝ,R.Lie) ∞ g x) (v : E) :
    barD (fun y => C (p.fromMatrix (g y) * (p.fromMatrix (g x))⁻¹)) x v =
      p.lieEquiv (barD (fun y => R.matrixChart 1 (g y * (g x)⁻¹)) x v) := by
  let _ := R.matrixLieGroupReal
  let u := fun y => g y * (g x)⁻¹
  let r := fun y => R.matrixChart 1 (u y)
  let F := fun z => C (p.e (R.matrixExp z))
  have hs : DifferentiableAt ℝ r x := (right_log_smooth hg).differentiableAt (by simp)
  have h₀ : u x = 1 := mul_inv_cancel _
  have hr : r x = 0 := by simp [r,h₀,R.matrixChart_self]
  have hd : HasFDerivAt F p.lieEquiv.toContinuousLinearMap (r x) := by
    rw [hr]
    exact p.lieEquiv_deriv
  have hc : ContinuousAt u x := hg.continuousAt.mul continuousAt_const
  have hm : u x ∈ (R.matrixChart 1).source := by rw [h₀]; exact R.matrixChart_mem _
  have he : (fun y => C (p.fromMatrix (g y) * (p.fromMatrix (g x))⁻¹)) =ᶠ[𝓝 x] F ∘ r := by
    filter_upwards [hc.eventually ((R.matrixChart 1).open_source.eventually_mem hm)] with y hy
    have hz : R.matrixExp (r y) = u y := by
      have hb := (R.matrixChart 1).left_inv hy
      rw [R.matrixChart_back,one_mul] at hb
      exact hb
    change _ = C (p.e (R.matrixExp (r y)))
    rw [hz]
    change _ = C (p.e (MatrixModel.up R (g y) * (MatrixModel.up R (g x))⁻¹))
    rw [map_mul,map_inv]
    rfl
  refine (barD_congr he v).trans ?_
  exact (barD_holomorphic_comp hd.differentiableAt hs v).trans
    (DFunLike.congr_fun hd.fderiv (barD r x v))

end AnalyticPresentation
end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
