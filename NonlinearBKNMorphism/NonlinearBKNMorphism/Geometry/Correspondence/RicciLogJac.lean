import Batteries.Tactic.OpenPrivate
import NonlinearBKNMorphism.Geometry.HarmonicMetric.DetVelocity
import NonlinearBKNMorphism.Geometry.Correspondence.CompactChart

/-!
# Holomorphic Jacobian and log density

In a fixed basis the change in log density under a linear isomorphism is
the logarithm of the squared modulus of its determinant. The time
derivative of the spatial determinant of a holomorphic flow is holomorphic.
-/

noncomputable section
open Filter
open scoped ContDiff Topology
namespace NonlinearBKNMorphism.RicciGenerator

open HarmonicMetric.DetMetric
open private transform from NonlinearBKNMorphism.Geometry.HarmonicMetric.DetVelocity

set_option maxHeartbeats 450000

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

def logJac (A : E →L[ℂ] E) := Real.log (‖LinearMap.det A.toLinearMap‖ ^ 2)

theorem det_ne_zero {A : E →L[ℂ] E} (ha : Function.Injective A) :
    LinearMap.det A.toLinearMap ≠ 0 := by
  intro h
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr ha)

theorem logJac_comp {A B : E →L[ℂ] E} (ha : Function.Injective A)
    (hb : Function.Injective B) :
    logJac (A.comp B) = logJac A + logJac B := by
  unfold logJac
  change Real.log (‖LinearMap.det (A.toLinearMap.comp B.toLinearMap)‖ ^ 2) = _
  rw [LinearMap.det_comp,norm_mul,mul_pow,Real.log_mul
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (det_ne_zero ha)))
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (det_ne_zero hb)))]

theorem logJac_square {A B C D : E →L[ℂ] E} (ha : Function.Injective A)
    (hb : Function.Injective B) (hc : Function.Injective C) (he : A.comp B = C.comp D) :
    logJac A + logJac B = logJac C + logJac D := by
  have hd : Function.Injective D := by
    intro x y h
    apply (ha.comp hb)
    change A.comp B x = A.comp B y
    rw [he]
    exact congrArg C h
  rw [← logJac_comp ha hb,← logJac_comp hc hd,he]

def spatialDet (F : ℂ × E → E) (z : ℂ × E) :=
  LinearMap.det (fderiv ℂ (fun y => F (z.1,y)) z.2).toLinearMap

def divergence (F : ℂ × E → E) (x : E) :=
  deriv (fun t => spatialDet F (t,x)) (0 : ℂ)

theorem spatialDet_smooth {F : ℂ × E → E} {z : ℂ × E} (h : AnalyticAt ℂ F z) :
    ContDiffAt ℂ ∞ (spatialDet F) z := by
  let _ := FiniteDimensional.completeSpace ℂ E
  have hT : ContDiffAt ℂ ∞ (fun w : ℂ × E => fderiv ℂ (fun y => F (w.1,y)) w.2) z := by
    apply (h.fderiv.contDiffAt.clm_comp
      (contDiffAt_const (c := ContinuousLinearMap.inr ℂ ℂ E))).congr_of_eventuallyEq
    filter_upwards [h.eventually_analyticAt] with w hw
    exact (hw.differentiableAt.hasFDerivAt.comp w.2 (hasFDerivAt_prodMk_right w.1 w.2)).fderiv
  classical
  let b := Module.finBasis ℂ E
  unfold spatialDet
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply]
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  apply contDiffAt_prod
  intro r _
  let L := (b.coord (σ r)).toContinuousLinearMap
  exact L.contDiff.contDiffAt.comp z (hT.clm_apply contDiffAt_const)

omit [FiniteDimensional ℂ E] in
theorem time_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : ℂ × E → V} {x : E} (h : ContDiffAt ℂ ∞ f (0,x)) :
    ContDiffAt ℂ ∞ (fun y => deriv (fun t : ℂ => f (t,y)) 0) x := by
  have hc : ContDiffAt ℂ ∞ (fun y : E => ((0 : ℂ),y)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  apply (((h.fderiv_right (m := ∞) (by simp)).comp x hc).clm_apply
    (contDiffAt_const (c := ((1 : ℂ),(0 : E))))).congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.eventually ((h.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))]
    with y hy
  exact ((hy.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) y))).deriv

end Linear

section Hermitian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem log_weight (H : Form E) {A : E →L[ℂ] E} (ha : Function.Injective A) :
    Real.log (weight (fun a b => H.form (A a) (A b))) =
      Real.log (weight (fun a b => H.form a b)) + logJac A := by
  let L := LinearEquiv.ofBijective A.toLinearMap
    ⟨ha, LinearMap.injective_iff_surjective.mp ha⟩
  have hw : weight (fun a b => H.form (A a) (A b)) =
      weight (fun a b => H.form a b) * ‖LinearMap.det A.toLinearMap‖ ^ 2 :=
    weight_change H (transform H L) L (fun _ _ => rfl)
  rw [hw,Real.log_mul (weight_pos H).ne'
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (det_ne_zero ha)))]
  rfl

theorem pull_weight_pos (H : Form E) {A : E →L[ℂ] E} (ha : Function.Injective A) :
    0 < weight (fun a b => H.form (A a) (A b)) := by
  let L := LinearEquiv.ofBijective A.toLinearMap
    ⟨ha, LinearMap.injective_iff_surjective.mp ha⟩
  exact weight_pos (transform H L)

end Hermitian
end NonlinearBKNMorphism.RicciGenerator
