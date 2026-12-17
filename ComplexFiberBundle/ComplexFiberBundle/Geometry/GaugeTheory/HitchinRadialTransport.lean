import ComplexFiberBundle.Geometry.GaugeTheory.HitchinConnectionRestriction
import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinHolonomyGroupoid

/-! # Differential of transport along short radial paths -/

noncomputable section

open Filter Set Asymptotics
open scoped Topology ContDiff Interval

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private def constPathLinear : A →ₗ[ℝ] C(Time,A) where
  toFun := ContinuousMap.const Time
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def constPath : A →L[ℝ] C(Time,A) :=
  (constPathLinear (A := A)).mkContinuous 1 fun v => by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg v)).2 fun _ => le_rfl

/-- The parallel-transport coefficient of the straight path from x to x+v
in the convention u' = -A(γ')u. -/
def radialCoefficient (a : C(E,E →L[ℝ] A)) (x v : E) : C(Time,A) :=
  ⟨fun t => -a (x + t.val • v) v, by
    have h : Continuous (fun t : Time => x + t.val • v) :=
      continuous_const.add (continuous_subtype_val.smul continuous_const)
    exact ((a.continuous.comp h).clm_apply continuous_const).neg⟩

omit [CompleteSpace A] in
@[simp] theorem radialCoefficient_zero (a : C(E,E →L[ℝ] A)) (x : E) :
    radialCoefficient a x 0 = 0 := by
  ext t
  change -(a (x + t.val • (0 : E))) 0 = 0
  simp

omit [CompleteSpace A] in
/-- Uniform-norm differential of the radial coefficient at the
constant path. Continuity of the one-form at the center suffices. -/
theorem hasFDerivAt_radialCoefficient (a : C(E,E →L[ℝ] A)) (x : E) :
    HasFDerivAt (radialCoefficient a x) (-(constPath.comp (a x))) 0 := by
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  apply isLittleO_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,near⟩ := Metric.continuousAt_iff.mp (a.continuous.continuousAt (x := x)) ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with v hv
  have vt : ‖v‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hv
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg v))).2
  intro t
  have dt : dist (x + t.val • v) x < δ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) t.property.2).trans_lt vt
  have ha : ‖a (x + t.val • v) - a x‖ ≤ ε := by
    exact (by simpa only [dist_eq_norm] using near dt : _ < ε).le
  rw [zero_add,radialCoefficient_zero,sub_zero]
  change ‖-a (x + t.val • v) v - -(a x) v‖ ≤ ε * ‖v‖
  calc
    _ = ‖(a (x + t.val • v) - a x) v‖ := by
      rw [ContinuousLinearMap.sub_apply]
      have e : -a (x + t.val • v) v - -(a x) v = -(a (x + t.val • v) v - a x v) := by abel
      rw [e,norm_neg]
    _ ≤ _ := ((a (x + t.val • v) - a x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg v))


omit [CompleteSpace A] in
private theorem volterra_zero : volterra (0 : C(Time,A)) = 0 := by
  ext f t
  simp [volterra_apply,extend]

private theorem solution_zero : solution (0 : C(Time,A)) = 1 := by
  symm
  refine solution_eq_of_ode (0 : C(Time,A)) 1 rfl ?_
  intro t _
  change HasDerivAt (fun _ : ℝ => (1 : A)) ((0 : A) * 1) t
  simpa only [zero_mul] using hasDerivAt_const t (1 : A)

private theorem solutionVariation_zero_const_end (u : A) :
    solutionVariation (0 : C(Time,A)) (constPath u) endTime = u := by
  have h := solutionVariation_integral (0 : C(Time,A)) (constPath u)
  rw [volterra_zero,ContinuousLinearMap.zero_apply,zero_add,solution_zero] at h
  rw [h,volterra_apply,mul_one]
  change (∫ _ in (0 : ℝ)..1, u) = u
  simp [intervalIntegral.integral_const]

private theorem contDiff_solutionVariation : ContDiff ℝ ∞ (solutionVariation : C(Time,A) → _) := by
  have h : ContDiff ℝ ∞ (solution : C(Time,A) → C(Time,A)) :=
    contDiff_iff_contDiffAt.mpr fun a => (analyticAt_solution a).contDiffAt
  have derivative : solutionVariation = fderiv ℝ (solution : C(Time,A) → C(Time,A)) :=
    funext fun a => (hasFDerivAt_solution a).fderiv.symm
  rw [derivative]
  exact (contDiff_infty_iff_fderiv.mp h).2

private theorem hasFDerivAt_varying_apply_zero {X U V W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {x : X} {a : X → U} {h : X → V} {D : X →L[ℝ] V}
    (map : U → V →L[ℝ] W) (da : DifferentiableAt ℝ a x)
    (smooth : DifferentiableAt ℝ map (a x)) (dh : HasFDerivAt h D x) (h0 : h x = 0) :
    HasFDerivAt (fun y => map (a y) (h y)) ((map (a x)).comp D) x := by
  have d := ((smooth.hasFDerivAt.comp x da.hasFDerivAt).clm_apply dh)
  refine d.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [h0]

/-- Endpoint transport for the straight path, parametrized by its displacement. -/
def radialTransport (a : C(E,E →L[ℝ] A)) (x v : E) : A :=
  solution (radialCoefficient a x v) endTime

/-- First variation of endpoint transport for the straight path. -/
def radialTransportVariation (a h : C(E,E →L[ℝ] A)) (x v : E) : A :=
  solutionVariation (radialCoefficient a x v) (radialCoefficient h x v) endTime

@[simp] theorem radialTransport_zero (a : C(E,E →L[ℝ] A)) (x : E) :
    radialTransport a x 0 = 1 := by simp [radialTransport,solution_zero]

omit [CompleteSpace A] in
@[simp] theorem radialTransportVariation_zero (a h : C(E,E →L[ℝ] A)) (x : E) :
    radialTransportVariation a h x 0 = 0 := by simp [radialTransportVariation]

theorem hasFDerivAt_radialTransport (a : C(E,E →L[ℝ] A)) (x : E) :
    HasFDerivAt (radialTransport a x) (-(a x)) 0 := by
  have outer : HasFDerivAt (fun b : C(Time,A) => solution b endTime)
      ((ContinuousMap.evalCLM ℝ endTime).comp (solutionVariation 0)) (radialCoefficient a x 0) := by
    rw [radialCoefficient_zero]
    exact hasFDerivAt_transport 0
  refine (outer.comp 0 (hasFDerivAt_radialCoefficient a x)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  change solutionVariation (0 : C(Time,A)) (-constPath (a x v)) endTime = -(a x v)
  rw [map_neg,ContinuousMap.neg_apply,solutionVariation_zero_const_end]

theorem hasFDerivAt_radialTransportVariation (a h : C(E,E →L[ℝ] A)) (x : E) :
    HasFDerivAt (radialTransportVariation a h x) (-(h x)) 0 := by
  let V : C(Time,A) → C(Time,A) →L[ℝ] C(Time,A) := solutionVariation
  have dV : DifferentiableAt ℝ V (radialCoefficient a x 0) :=
    ((contDiff_solutionVariation (A := A)).differentiable (by simp)).differentiableAt
  have d := hasFDerivAt_varying_apply_zero (x := (0 : E)) V
    (hasFDerivAt_radialCoefficient a x).differentiableAt dV
    (hasFDerivAt_radialCoefficient h x) (radialCoefficient_zero h x)
  let evaluation : C(Time,A) →L[ℝ] A := ContinuousMap.evalCLM ℝ endTime
  refine (evaluation.hasFDerivAt.comp 0 d).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.neg_apply,radialCoefficient_zero,map_neg]
  exact congrArg Neg.neg (solutionVariation_zero_const_end (h x v))

end NonlinearHodge.PaperGeometry.RelativeHolonomy
