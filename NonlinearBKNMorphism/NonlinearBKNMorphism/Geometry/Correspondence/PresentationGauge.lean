import NonlinearBKNMorphism.Geometry.Correspondence.PresentationSmooth
import NonlinearBKNMorphism.Geometry.Correspondence.PureGaugeFlat
import NonlinearBKNMorphism.Geometry.Correspondence.LieHomBracket

/-!
# Naturality of the left logarithmic derivative

The flat-frame coefficient is obtained by differentiating a map
normalized at the point in question. A homomorphism commutes with
this normalization.
-/

noncomputable section
open scoped Manifold ContDiff
namespace NonlinearBKNMorphism.Coupling.Associated

open Global

variable {G H E F B : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [Group H] [TopologicalSpace H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ChartedSpace F H] [LieGroup 𝓘(ℝ,F) ∞ H]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {g : B → G} {s : B}

theorem map_gaugeForm (f : G →* H) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hg : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,E) g s) (a : B) :
    D E F f 1 (gaugeForm E g s a) = gaugeForm F (f ∘ g) s a := by
  let u := fun x : G => (g s)⁻¹ * x
  let v := fun y : H => (f (g s))⁻¹ * y
  have hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ u := contMDiff_const.mul contMDiff_id
  have hv : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ v := contMDiff_const.mul contMDiff_id
  have hm := hf.mdifferentiable (by simp)
  have h₁ := mfderiv_comp (g s) (hm _) (hu.mdifferentiable (by simp) _)
  have h₂ := mfderiv_comp (g s) (hv.mdifferentiable (by simp) _) (hm _)
  have he : f ∘ u = v ∘ f := by
    funext x
    simp only [Function.comp_apply,u,v,map_mul,map_inv]
  rw [he] at h₁
  have h : D E F f (u (g s)) (D E E u (g s) (D B E g s a)) =
      D F F v (f (g s)) (D E F f (g s) (D B E g s a)) :=
    DFunLike.congr_fun (h₁.symm.trans h₂) (D B E g s a)
  rw [show u (g s) = 1 from inv_mul_cancel _] at h
  have hd : D B F (f ∘ g) s a = D E F f (g s) (D B E g s a) :=
    DFunLike.congr_fun (mfderiv_comp s (hm _) hg) a
  exact h.trans (congrArg (D F F v (f (g s))) hd.symm)

end NonlinearBKNMorphism.Coupling.Associated

namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
open NonlinearHodge.PaperGeometry
attribute [local instance] MatrixModel.topology MatrixModel.atlas
local instance presentationGaugeReal (S : ComplexManifold) : NormedSpace ℝ S.model :=
  NormedSpace.restrictScalars ℝ ℂ S.model

universe u
namespace AnalyticPresentation
variable {R : ReductiveGroup} (p : R.AnalyticPresentation)

theorem differential_adjoint (g : R.Points) (a : MatrixModel.Model.{u} R) :
    p.differential (adjoint (MatrixModel.Model.{u} R) g a) =
      adjoint p.G.model (p.e g) (p.differential a) := by
  let _ := MatrixModel.realLie.{u} R
  let _ := p.realLie
  exact (forward_real.{u} p 1 _).symm.trans
    ((map_adjoint p.e.toMonoidHom (forward_smooth.{u} p) g a).trans
      (congrArg (adjoint p.G.model (p.e g)) (p.forward_real 1 a)))

theorem symm_differential_adjoint (g : p.G.carrier) (a : p.G.model) :
    (differential.{u} p).symm (adjoint p.G.model g a) =
      adjoint (MatrixModel.Model.{u} R) (p.e.symm g) ((differential.{u} p).symm a) := by
  let _ := MatrixModel.realLie.{u} R
  let _ := p.realLie
  exact (backward_real.{u} p 1 _).symm.trans
    ((map_adjoint p.e.symm.toMonoidHom (backward_smooth.{u} p) g a).trans
      (congrArg (adjoint (MatrixModel.Model.{u} R) (p.e.symm g)) (backward_real.{u} p 1 a)))

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {s : B}

theorem differential_gaugeForm {g : B → R.Points}
    (hg : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,MatrixModel.Model.{u} R) g s) (a : B) :
    p.differential (gaugeForm (MatrixModel.Model.{u} R) g s a) =
      gaugeForm p.G.model (p.e ∘ g) s a := by
  let _ := MatrixModel.realLie.{u} R
  let _ := p.realLie
  exact (forward_real.{u} p 1 _).symm.trans
    (map_gaugeForm p.e.toMonoidHom (forward_smooth.{u} p) hg a)

theorem symm_differential_gaugeForm {g : B → p.G.carrier}
    (hg : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,p.G.model) g s) (a : B) :
    (differential.{u} p).symm (gaugeForm p.G.model g s a) =
      gaugeForm (MatrixModel.Model.{u} R) (p.e.symm ∘ g) s a := by
  let _ := MatrixModel.realLie.{u} R
  let _ := p.realLie
  exact (backward_real.{u} p 1 _).symm.trans
    (map_gaugeForm p.e.symm.toMonoidHom (backward_smooth.{u} p) hg a)

end AnalyticPresentation
end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
