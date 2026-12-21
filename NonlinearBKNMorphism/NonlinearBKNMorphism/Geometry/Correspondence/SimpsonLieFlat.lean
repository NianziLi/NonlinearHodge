import NonlinearBKNMorphism.Geometry.Correspondence.SimpsonWirtinger
import NonlinearBKNMorphism.Geometry.Correspondence.PresentationBar

/-! # The principal Simpson equations in the exponential Lie algebra -/

noncomputable section
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Lemma54 (principal02 principal11 unitProduct)
open NzLean.DifferentialGeometry.Lemma232 (algebraBracket)
open NonlinearBKNMorphism.ClassicalBundles.Principal
open NonlinearBKNMorphism.Dolbeault
open scoped ContDiff

namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup.AnalyticPresentation

local instance (Y : ComplexManifold.{0}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance (Y : ComplexManifold.{0}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model

variable {R : ReductiveGroup} (p : R.AnalyticPresentation) (S : ComplexManifold.{0})
    {α : S.model → S.model →L[ℝ] p.G.model} {x : S.model}

/-- The right Maurer–Cartan equation in the matrix Lie algebra, before integration. -/
theorem lieFlatAt_of_principal02 (hα : ContDiffAt ℝ ∞ α x)
    (h02 : ∀ u v, principal02 S p.G (fun w z => -form01 α (x + z) w) u v = 0) :
    R.LieFlatAt (fun z u => p.lieEquiv.symm (form01 α z u)) x :=
  p.to_lieFlatAt (groupFlatAt_of_principal02 S p.G hα h02)

/-- The mixed equation in the same Lie algebra and with the same sign. -/
theorem lie_mixed_of_principal11 (hα : ContDiffAt ℝ ∞ α x)
    (h11 : ∀ u v, principal11 S p.G (fun w z => -form01 α (x + z) w)
      (fun w z => form10 α (x + z) w) u v = 0) (u v : S.model) :
    barD (fun z => p.lieEquiv.symm (form10 α z v)) x u =
      bracket R.expFrame (p.lieEquiv.symm (form01 α x u)) (p.lieEquiv.symm (form10 α x v)) := by
  let P := p.lieEquiv.symm.toContinuousLinearMap
  have h := barD_holomorphic_comp (f := fun z => form10 α z v) (g := P) P.differentiableAt
    ((form10_smooth hα v).differentiableAt (by simp)) u
  rw [P.fderiv, barD_form10_of_principal11 S p.G hα h11 u v] at h
  exact h.trans (p.lieEquiv_symm_bracket _ _)

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup.AnalyticPresentation
