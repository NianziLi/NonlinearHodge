import NonlinearBKNMorphism.Geometry.Correspondence.PresentationDerivative
import NonlinearBKNMorphism.Geometry.Correspondence.LieHomBracket

/-!
# Real smoothness and differentials of the presentation equivalence

The analytic group and the matrix group have smooth underlying real
Lie structures. On a tangent vector both real differentials agree
with their complex counterparts.
-/

noncomputable section
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Subfibrations NonlinearBKNMorphism.Graphs.Suspension
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

attribute [local instance] MatrixModel.topology MatrixModel.atlas MatrixModel.liftedManifold
universe u

namespace AnalyticPresentation

local instance (Y : ComplexManifold.{0}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance (Y : ComplexManifold.{0}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model

variable {R : ReductiveGroup} (p : R.AnalyticPresentation)

theorem realLie : LieGroup 𝓘(ℝ,p.G.model) ∞ p.G.carrier := by
  let _ : ChartedSpace (p.G.model × p.G.model) (p.G.carrier × p.G.carrier) :=
    prodChartedSpace p.G.model p.G.carrier p.G.model p.G.carrier
  have h : LieGroup 𝓘(ℂ,p.G.model) ∞ p.G.carrier := LieGroup.of_le le_top
  refine {
    toIsManifold := realAtlasOfComplex _ _
    contMDiff_mul := ?_
    contMDiff_inv := smooth_of_complex h.contMDiff_inv }
  have hm := h.contMDiff_mul
  rw [← modelWithCornersSelf_prod] at hm ⊢
  exact smooth_of_complex hm

theorem forward_smooth :
    ContMDiff 𝓘(ℝ,MatrixModel.Model.{u} R) 𝓘(ℝ,p.G.model) ∞ p.e :=
  real_smooth (forward_holomorphic.{u} p)

theorem backward_smooth :
    ContMDiff 𝓘(ℝ,p.G.model) 𝓘(ℝ,MatrixModel.Model.{u} R) ∞ p.e.symm :=
  real_smooth (backward_holomorphic.{u} p)

private theorem real_eq_complex {E V X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace V Y]
    {f : X → Y} {x : X} (hc : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,V) f x)
    (hr : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,V) f x) (v : E) :
    D E V f x v = mfderiv 𝓘(ℂ,E) 𝓘(ℂ,V) f x v := by
  let a := chartAt E x x
  let g := chartAt V (f x) ∘ f ∘ (chartAt E x).symm
  have h : DifferentiableWithinAt ℂ g (Set.range (id : E → E)) a :=
    hc.differentiableWithinAt_writtenInExtChartAt
  rw [Set.range_id,differentiableWithinAt_univ] at h
  unfold D mfderiv
  rw [ite_eq_left hr,ite_eq_left hc]
  change fderivWithin ℝ g (Set.range (id : E → E)) a v =
    fderivWithin ℂ g (Set.range (id : E → E)) a v
  rw [Set.range_id,fderivWithin_univ,fderivWithin_univ,(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

theorem forward_real (x : R.Points) (v : MatrixModel.Model.{u} R) :
    D (MatrixModel.Model.{u} R) p.G.model p.e x v = p.forwardD x v :=
  real_eq_complex (forward_holomorphic.{u} p x)
    ((forward_smooth.{u} p).mdifferentiable (by simp) x) v

theorem backward_real (y : p.G.carrier) (w : p.G.model) :
    D p.G.model (MatrixModel.Model.{u} R) p.e.symm y w = backwardD.{u} p y w :=
  real_eq_complex (backward_holomorphic.{u} p y)
    ((backward_smooth.{u} p).mdifferentiable (by simp) y) w

end AnalyticPresentation
end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
