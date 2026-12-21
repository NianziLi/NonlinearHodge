import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedFactors
import NonlinearBKNMorphism.Geometry.HarmonicMetric.FlatCurvature
import NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm

/-!
# The degree-one theta weight times the hyperplane metric

The normalized Levi form in an arbitrary holomorphic parameter is the
pullback of the flat times Fubini–Study tensor.
-/

noncomputable section
open Set Filter Topology Complex
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace NonlinearBKNMorphism.Polarized.Jumping.FlatFS
open Subfibrations (levi levi_apply levi_pull)

set_option maxHeartbeats 850000

def thetaWeight (x : Z) := (x 0).im ^ 2

theorem theta_smooth : ContDiff ℝ ∞ thetaWeight :=
  (iy 0).contDiff.pow 2

private theorem theta_gradient (x v : Z) :
    fderiv ℝ thetaWeight x v = 2 * (x 0).im * (v 0).im := by
  have h := ((iy 0).hasFDerivAt (x := x)).pow 2
  rw [show fderiv ℝ thetaWeight x = _ from h.fderiv]
  simp [iy]

private theorem theta_hessian (x v w : Z) :
    fderiv ℝ (fderiv ℝ thetaWeight) x v w = 2 * (v 0).im * (w 0).im := by
  let T := (2:ℝ) • (iy 0).smulRight (iy 0)
  have h : fderiv ℝ thetaWeight = T := by
    ext y z
    rw [theta_gradient]
    change 2 * (y 0).im * (z 0).im = 2 * ((y 0).im * (z 0).im)
    ring
  rw [h,T.fderiv]
  change 2 * ((v 0).im * (w 0).im) = _
  ring

theorem theta_curv (x v w : Z) : curv thetaWeight x v w = area 0 v w := by
  rw [curv_apply,theta_hessian,theta_hessian]
  simp [area_apply]
  ring

def linePotential (x : Z) : ℝ := thetaWeight x + potential 0 (2*Real.pi)⁻¹ x

theorem linePotential_apply (x : Z) :
    linePotential x = (x 0).im ^ 2 + Factors.weight (x 1) := by
  rw [linePotential,thetaWeight,Factors.weight,potential,zero_add,div_eq_inv_mul,
    Complex.sq_norm,Complex.normSq_apply]
  rw [show denom x = 1 + ((x 1).re * (x 1).re + (x 1).im * (x 1).im) by unfold denom;ring]

theorem linePotential_smooth : ContDiff ℝ ∞ linePotential :=
  theta_smooth.add (potential_smooth _ _)

theorem linePotential_curv (x v w : Z) :
    curv linePotential x v w = metric 1 (Real.pi)⁻¹ x v w := by
  let f := potential 0 (2*Real.pi)⁻¹
  have hf : ContDiff ℝ ∞ f := potential_smooth _ _
  have he : fderiv ℝ linePotential = fderiv ℝ thetaWeight + fderiv ℝ f :=
    funext fun y => fderiv_add (theta_smooth.differentiable (by simp) y)
      (hf.differentiable (by simp) y)
  have h : curv linePotential x v w = curv thetaWeight x v w + curv f x v w := by
    rw [curv_apply,he,fderiv_add ((theta_smooth.fderiv_right (m := ∞) (by simp)).differentiable
      (by simp) x) ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x),
      curv_apply,curv_apply]
    simp only [add_apply]
    ring
  rw [h,theta_curv,curv_potential,metric_apply]
  ring

theorem linePotential_pull {g : Z → Z} {x : Z} (hg : ContDiffAt ℂ ∞ g x) (v w : Z) :
    curv (linePotential ∘ g) x v w =
      metric 1 (Real.pi)⁻¹ (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
  have hf := linePotential_smooth.contDiffAt (x := g x)
  rw [curv_apply,← levi_apply (hf.comp x (hg.restrict_scalars ℝ)),
    levi_pull hf hg,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have he : fderiv ℝ g x ∘ ![v,w] = ![fderiv ℝ g x v,fderiv ℝ g x w] := by
    funext i; fin_cases i <;> rfl
  rw [he,levi_apply hf,← curv_apply,linePotential_curv]

end NonlinearBKNMorphism.Polarized.Jumping.FlatFS

