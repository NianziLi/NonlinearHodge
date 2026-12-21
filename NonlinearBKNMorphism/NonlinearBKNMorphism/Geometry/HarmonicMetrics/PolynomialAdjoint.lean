import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AlgebraicLineDuality
import NonlinearBKNMorphism.Algebra.LieTheory.AdjointDifferential
import NonlinearBKNMorphism.Analysis.HarmonicMaps.CartanExponentialCalculus

noncomputable section

open scoped Manifold ContDiff Topology
open ComplexFiberBundle.Geometry.HarmonicMetrics.AlgebraicTangents
open ComplexFiberBundle.Analysis.HarmonicMaps.Cartan
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open ComplexFiberBundle.Algebra.LieGroups.FixedClassLift

namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup.AnalyticPresentation

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {R : ReductiveGroup} (p : R.AnalyticPresentation)
    (c : ExpChart p.G.carrier p.G.model)

/-- The representation in the same tangent model as the exponential
used in the displacement estimates. -/
def adjointAction : R.Points →* Module.End ℂ p.G.model where
  toFun g := (c.Ad (p.e g)).toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro x
    change c.Ad (p.e 1) x = x
    rw [map_one,adOne]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change c.Ad (p.e (g*h)) x = c.Ad (p.e g) (c.Ad (p.e h) x)
    rw [map_mul,adMul]

/-- Pull back a linear coefficient of Ad by the differential of the
faithful matrix representation and a linear retraction. The resulting
polynomial uses matrix and inverse matrix coordinates. -/
theorem polynomialAdjoint
    (hol : MDifferentiable 𝓘(ℂ,p.G.model) 𝓘(ℂ,p.G.model) c.exp) :
    Regular (p.adjointAction c) := by
  let j := R.subgroup.subtype.comp p.e.symm.toMonoidHom
  have inj : Function.Injective j := Subtype.val_injective.comp p.e.symm.injective
  have diff : DifferentiableAt ℂ (localRep c j) 0 := by
    have d := (p.analytic.mdifferentiable (by simp) (c.exp 0)).comp 0 (hol 0)
    have e := R.coords.symm.differentiableAt.comp 0
      (mdifferentiableAt_iff_differentiableAt.mp d)
    have eq : localRep c j =
        fun x : p.G.model => (R.coords.symm (R.coord (p.e.symm (c.exp x)))).1 := by
      funext x
      rw [← R.coords_rep,R.coords.symm_apply_apply]
      rfl
    rw [eq]
    exact e.fst
  let D := tangentRep c j
  obtain ⟨q,hq⟩ := LinearMap.exists_leftInverse_of_injective D
    (LinearMap.ker_eq_bot.mpr (tangent_injective c j inj diff))
  intro l v
  refine ⟨coeffPoly (D v) (l.comp q),?_⟩
  intro g
  have eq : j (p.e g) = g.val := congrArg Subtype.val (p.e.symm_apply_apply g)
  change MvPolynomial.eval (entries g.val) (coeffPoly (D v) (l.comp q)) = l (c.Ad (p.e g) v)
  rw [eval_coeffPoly,← eq]
  change l (q (conjugate (j (p.e g)) (tangentRep c j v))) = _
  rw [← tangent_ad c j diff]
  exact congrArg l (LinearMap.congr_fun hq (c.Ad (p.e g) v))

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup.AnalyticPresentation
end
