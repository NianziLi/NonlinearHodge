import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Order.Compact

/-! # Analytic dependence of parallel transport along a fixed segment -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff Interval

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

abbrev Time := ↥(Set.Icc (0 : ℝ) 1)

def zeroTime : Time := ⟨0,by simp⟩

def endTime : Time := ⟨1,by simp⟩

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def extend (f : C(Time,A)) : ℝ → A :=
  f ∘ Set.projIcc 0 1 zero_le_one

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem extend_continuous (f : C(Time,A)) : Continuous (extend f) :=
  f.continuous.comp continuous_projIcc

private def primitiveLinear : C(Time,A) →ₗ[ℝ] C(Time,A) where
  toFun f :=
    ⟨fun t => ∫ u in (0 : ℝ)..t.val, extend f u,
      (intervalIntegral.continuous_primitive
        (fun a b => (extend_continuous f).intervalIntegrable a b) 0).comp continuous_subtype_val⟩
  map_add' f g := by
    ext t
    exact intervalIntegral.integral_add ((extend_continuous f).intervalIntegrable _ _)
      ((extend_continuous g).intervalIntegrable _ _)
  map_smul' c f := by
    ext t
    exact intervalIntegral.integral_smul c (extend f)

omit [CompleteSpace A] in
private theorem norm_primitiveLinear_le (f : C(Time,A)) : ‖primitiveLinear f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).2
  intro t
  calc
    ‖primitiveLinear f t‖ ≤ ‖f‖ * |(t : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t.val) (f := extend f)
        (fun u _ => ContinuousMap.norm_coe_le_norm f (Set.projIcc 0 1 zero_le_one u))
    _ ≤ ‖f‖ := by
      simpa only [sub_zero, abs_of_nonneg t.property.1, mul_one] using
        mul_le_mul_of_nonneg_left t.property.2 (norm_nonneg f)

/-- Integration from the initial endpoint as a bounded operator on
continuous functions with the uniform norm. -/
def primitive : C(Time,A) →L[ℝ] C(Time,A) :=
  (primitiveLinear (A := A)).mkContinuous 1 norm_primitiveLinear_le

/-- Volterra operator for the equation (u'=a u) in a fixed frame. -/
private def volterraLinear : C(Time,A) →L[ℝ] (C(Time,A) →L[ℝ] C(Time,A)) :=
  (ContinuousLinearMap.compL ℝ C(Time,A) C(Time,A) C(Time,A) primitive).comp
    (ContinuousLinearMap.mul ℝ C(Time,A))

def volterra (a : C(Time,A)) : C(Time,A) →L[ℝ] C(Time,A) :=
  (volterraLinear (A := A)) a

omit [CompleteSpace A] in
@[simp] theorem volterra_apply (a f : C(Time,A)) (t : Time) :
    volterra a f t = ∫ u in (0 : ℝ)..t.val, extend (a * f) u := rfl

omit [CompleteSpace A] in
theorem norm_volterra_le (a : C(Time,A)) : ‖volterra a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
  intro f
  have h := ContinuousLinearMap.le_opNorm (primitive : C(Time,A) →L[ℝ] C(Time,A)) (a * f)
  have hp : ‖(primitive : C(Time,A) →L[ℝ] C(Time,A))‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one norm_primitiveLinear_le
  calc
    ‖volterra a f‖ ≤ ‖(primitive : C(Time,A) →L[ℝ] C(Time,A))‖ * ‖a * f‖ := h
    _ ≤ ‖a * f‖ := by simpa using mul_le_mul_of_nonneg_right hp (norm_nonneg (a * f))
    _ ≤ ‖a‖ * ‖f‖ := norm_mul_le a f

omit [CompleteSpace A] in
/-- Iterated time integration supplies a factorial in the denominator,
regardless of the size of the coefficient. -/
theorem norm_volterra_pow_apply (a f : C(Time,A)) (n : ℕ) (t : Time) :
    ‖(volterra a ^ n) f t‖ ≤ ‖a‖ ^ n * ‖f‖ * t.val ^ n / (n.factorial : ℝ) := by
  induction n generalizing t with
  | zero =>
    simpa [ContinuousLinearMap.one_def] using ContinuousMap.norm_coe_le_norm f t
  | succ n ih =>
    let g : C(Time,A) := (volterra a ^ n) f
    let c : ℝ := ‖a‖ ^ (n + 1) * ‖f‖ / (n.factorial : ℝ)
    have major (u : ℝ) (hu : u ∈ Icc (0 : ℝ) t.val) : ‖extend (a * g) u‖ ≤ c * u ^ n := by
      have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans t.property.2⟩
      let v : Time := ⟨u,hu'⟩
      have val : extend (a * g) u = a v * g v := by
        rw [extend, Function.comp_apply, Set.projIcc_of_mem zero_le_one hu']
        rfl
      rw [val]
      calc
        ‖a v * g v‖ ≤ ‖a v‖ * ‖g v‖ := norm_mul_le _ _
        _ ≤ ‖a‖ * ‖g v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm a _) (norm_nonneg _)
        _ ≤ ‖a‖ * (‖a‖ ^ n * ‖f‖ * u ^ n / (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (ih v) (norm_nonneg _)
        _ = c * u ^ n := by dsimp [c]; rw [pow_succ']; ring
    rw [pow_succ', ContinuousLinearMap.mul_apply, volterra_apply]
    change ‖∫ u in (0 : ℝ)..t.val, extend (a * g) u‖ ≤ _
    calc
      _ ≤ ∫ u in (0 : ℝ)..t.val, ‖extend (a * g) u‖ :=
        intervalIntegral.norm_integral_le_integral_norm t.property.1
      _ ≤ ∫ u in (0 : ℝ)..t.val, c * u ^ n :=
        intervalIntegral.integral_mono_on t.property.1
          ((extend_continuous (a * g)).norm.intervalIntegrable 0 t.val)
          ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable 0 t.val) major
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
          sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        dsimp [c]
        rw [div_mul_div_comm, mul_comm (↑n + 1 : ℝ) (↑n.factorial : ℝ)]


private theorem isUnit_one_sub_of_norm_pow_le {R : Type*} [NormedRing R] [CompleteSpace R]
    (v : R) (c : ℝ) (bound : ∀ n : ℕ, ‖v ^ n‖ ≤ c ^ n / (n.factorial : ℝ)) :
    IsUnit (1 - v) := by
  have summable : Summable (fun n : ℕ => v ^ n) :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial c) bound
  let total := ∑' n : ℕ, v ^ n
  have shift : 1 + (∑' n : ℕ, v ^ (n + 1)) = total := by
    simpa only [pow_zero] using (summable.tsum_eq_zero_add).symm
  have left : v * total = ∑' n : ℕ, v ^ (n + 1) := by
    change v * (∑' n : ℕ, v ^ n) = _
    rw [← summable.tsum_mul_left]
    exact tsum_congr fun n => (pow_succ' v n).symm
  have right : total * v = ∑' n : ℕ, v ^ (n + 1) := by
    change (∑' n : ℕ, v ^ n) * v = _
    rw [← summable.tsum_mul_right]
    exact tsum_congr fun n => (pow_succ v n).symm
  refine ⟨⟨1 - v,total,?_,?_⟩,rfl⟩
  · rw [sub_mul,one_mul,left,← shift,add_sub_cancel_right]
  · rw [mul_sub,mul_one,right,← shift,add_sub_cancel_right]

omit [CompleteSpace A] in
private theorem norm_volterra_pow_le (a : C(Time,A)) (n : ℕ) :
    ‖volterra a ^ n‖ ≤ ‖a‖ ^ n / (n.factorial : ℝ) := by
  have h0 : 0 ≤ ‖a‖ ^ n / (n.factorial : ℝ) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound (volterra a ^ n) h0 ?_
  intro f
  refine (ContinuousMap.norm_le ((volterra a ^ n) f) (mul_nonneg h0 (norm_nonneg f))).2 ?_
  intro t
  have h := norm_volterra_pow_apply a f n t
  have hOne : t.val ^ n ≤ 1 := pow_le_one₀ t.property.1 t.property.2
  calc
    _ ≤ ‖a‖ ^ n * ‖f‖ * t.val ^ n / (n.factorial : ℝ) := h
    _ ≤ ‖a‖ ^ n * ‖f‖ / (n.factorial : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hOne (mul_nonneg (pow_nonneg (norm_nonneg a) n) (norm_nonneg f))
    _ = _ := by ring

/-- The factorial estimate makes the Volterra resolvent invertible
on the entire interval for every continuous coefficient. -/
theorem isUnit_one_sub_volterra (a : C(Time,A)) : IsUnit (1 - volterra a) := by
  letI : CompleteSpace (C(Time,A) →L[ℝ] C(Time,A)) := inferInstance
  exact isUnit_one_sub_of_norm_pow_le (R := C(Time,A) →L[ℝ] C(Time,A))
    (volterra a) ‖a‖ (norm_volterra_pow_le a)

/-- The parallel solution with initial value `1`. -/
def solution (a : C(Time,A)) : C(Time,A) :=
  Ring.inverse (1 - volterra a) 1

theorem solution_integral (a : C(Time,A)) :
    solution a = 1 + volterra a (solution a) := by
  have unit := isUnit_one_sub_volterra a
  have h := congrArg (fun T : C(Time,A) →L[ℝ] C(Time,A) => T 1)
    (Ring.mul_inverse_cancel (1 - volterra a) unit)
  have h' : solution a - volterra a (solution a) = 1 := h
  exact sub_eq_iff_eq_add.mp h'

theorem solution_initial (a : C(Time,A)) :
    solution a zeroTime = 1 := by
  have h := DFunLike.congr_fun (solution_integral a) zeroTime
  simpa [zeroTime] using h

/-- The integral solution satisfies the parallel-transport ODE at each
interior point. -/
theorem solution_hasDerivAt (a : C(Time,A))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (extend (solution a)) (extend a t * extend (solution a) t) t := by
  let rhs := extend (a * solution a)
  have hContinuous : Continuous rhs := extend_continuous _
  have h := intervalIntegral.integral_hasDerivAt_right
    (hContinuous.intervalIntegrable 0 t)
    hContinuous.aestronglyMeasurable.stronglyMeasurableAtFilter hContinuous.continuousAt
  have eq : ∀ᶠ y in 𝓝 t, extend (solution a) y = 1 + ∫ u in (0 : ℝ)..y, rhs u := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
    have hy' : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy
    simpa [extend, rhs, Set.projIcc_of_mem zero_le_one hy'] using
      DFunLike.congr_fun (solution_integral a) (⟨y,hy'⟩ : Time)
  exact (HasDerivAt.const_add 1 h).congr_of_eventuallyEq eq

/-- Any continuous framed solution with the same initial value and ODE
is the constructed solution, by the fundamental theorem of calculus
and invertibility of the Volterra resolvent. -/
theorem solution_eq_of_ode (a u : C(Time,A)) (atZero : u zeroTime = 1)
    (ode : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (extend u) (extend a t * extend u t) t) :
    u = solution a := by
  have eq : u = 1 + volterra a u := by
    ext t
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      t.property.1 (extend_continuous u).continuousOn
      (fun x hx => ode x ⟨hx.1, hx.2.trans_le t.property.2⟩)
      ((extend_continuous (a * u)).intervalIntegrable 0 t.val)
    have hz : extend u 0 = 1 := by
      simpa [extend, zeroTime, Set.projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Icc 0 1 by simp)]
        using atZero
    have ht : extend u t.val = u t := by
      simp [extend, Set.projIcc_of_mem zero_le_one t.property]
    change u t = 1 + ∫ x in (0 : ℝ)..t.val, extend a x * extend u x
    rw [h,ht,hz]
    abel
  let L : C(Time,A) →L[ℝ] C(Time,A) := 1 - volterra a
  have hL : L u = 1 := by
    change u - volterra a u = 1
    exact sub_eq_iff_eq_add.mpr eq
  have h := congrArg (Ring.inverse L : C(Time,A) →L[ℝ] C(Time,A)) hL
  have inverse_left : Ring.inverse L * L = 1 := Ring.inverse_mul_cancel _ (isUnit_one_sub_volterra a)
  have eq' : (Ring.inverse L * L) u = solution a := h
  rw [inverse_left] at eq'
  exact eq'

private theorem analyticAt_resolvent_apply {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (L : E →L[ℝ] (V →L[ℝ] V)) (a : E) (u : V) (unit : IsUnit (1 - L a)) :
    AnalyticAt ℝ (fun b => Ring.inverse (1 - L b) u) a := by
  have inv : ContDiffAt ℝ ω (Ring.inverse : (V →L[ℝ] V) → (V →L[ℝ] V)) (1 - L a) := by
    rw [← unit.unit_spec]
    exact contDiffAt_ringInverse ℝ unit.unit
  have arg : ContDiffAt ℝ ω (fun b : E => 1 - L b) a :=
    contDiffAt_const.sub L.contDiff.contDiffAt
  have initial : ContDiffAt ℝ ω (fun _ : E => u) a := contDiffAt_const
  exact ((inv.comp a arg).clm_apply initial).analyticAt

/-- The uniform-norm dependence on the coefficient is analytic. -/
theorem analyticAt_solution (a : C(Time,A)) :
    AnalyticAt ℝ (solution : C(Time,A) → C(Time,A)) a := by
  have hu : IsUnit (1 - (volterraLinear (A := A)) a) := isUnit_one_sub_volterra a
  have h := analyticAt_resolvent_apply (E := C(Time,A)) (V := C(Time,A))
    (volterraLinear (A := A)) a 1 hu
  exact h

theorem analyticAt_transport (a : C(Time,A)) :
    AnalyticAt ℝ (fun b : C(Time,A) => solution b endTime) a :=
  ((ContinuousMap.evalCLM ℝ endTime : C(Time,A) →L[ℝ] A).contDiff.contDiffAt.comp a
    (analyticAt_solution a).contDiffAt).analyticAt


/-- The response of normalized transport to a variation of the
connection coefficient. -/
def solutionVariation (a : C(Time,A)) : C(Time,A) →L[ℝ] C(Time,A) :=
  (Ring.inverse (1 - volterra a)).comp
    ((ContinuousLinearMap.apply ℝ C(Time,A) (solution a)).comp volterraLinear)

private theorem hasFDerivAt_of_resolvent_equation {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : E →L[ℝ] (V →L[ℝ] V)) (k : V) (u : E → V) (a : E)
    (eq : ∀ b, u b = k + L b (u b)) (smooth : DifferentiableAt ℝ u a)
    (unit : IsUnit (1 - L a)) :
    HasFDerivAt u ((Ring.inverse (1 - L a)).comp
      ((ContinuousLinearMap.apply ℝ V (u a)).comp L)) a := by
  let T := fderiv ℝ u a
  have du : HasFDerivAt u T a := smooth.hasFDerivAt
  have dEq := (L.hasFDerivAt.clm_apply du).const_add k
  have lin := du.unique (dEq.congr_of_eventuallyEq (Eventually.of_forall eq))
  refine du.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
  have changeEquation : T h = L a (T h) + L h (u a) := DFunLike.congr_fun lin h
  have applyCoeff : (1 - L a) (T h) = L h (u a) := by
    change T h - L a (T h) = L h (u a)
    exact sub_eq_iff_eq_add.mpr (changeEquation.trans (add_comm _ _))
  have inverse_left := Ring.inverse_mul_cancel (1 - L a) unit
  have result : (Ring.inverse (1 - L a) * (1 - L a)) (T h) =
      Ring.inverse (1 - L a) (L h (u a)) := congrArg (↑(Ring.inverse (1 - L a))) applyCoeff
  simpa only [inverse_left, one_apply_eq_self] using! result

/-- Differentiating the Volterra equation and inverting its
linear part computes the derivative in the uniform norm. -/
theorem hasFDerivAt_solution (a : C(Time,A)) :
    HasFDerivAt solution (solutionVariation a) a :=
  hasFDerivAt_of_resolvent_equation (E := C(Time,A)) (V := C(Time,A))
    (volterraLinear (A := A)) 1 solution a solution_integral
    (analyticAt_solution a).differentiableAt (isUnit_one_sub_volterra a)

theorem hasFDerivAt_transport (a : C(Time,A)) :
    HasFDerivAt (fun b => solution b endTime)
      ((ContinuousMap.evalCLM ℝ endTime).comp (solutionVariation a)) a :=
  (ContinuousMap.evalCLM ℝ endTime : C(Time,A) →L[ℝ] A).hasFDerivAt.comp a (hasFDerivAt_solution a)

/-- The differential satisfies the inhomogeneous Volterra equation. -/
theorem solutionVariation_integral (a h : C(Time,A)) :
    solutionVariation a h = volterra a (solutionVariation a h) + volterra h (solution a) := by
  let L : C(Time,A) →L[ℝ] C(Time,A) := 1 - volterra a
  have hL : L * Ring.inverse L = 1 := Ring.mul_inverse_cancel _ (isUnit_one_sub_volterra a)
  have e := DFunLike.congr_fun hL (volterra h (solution a))
  have e' : solutionVariation a h - volterra a (solutionVariation a h) = volterra h (solution a) := e
  simpa only [add_comm] using sub_eq_iff_eq_add.mp e'


omit [NormedAlgebra ℝ A] [CompleteSpace A] in
@[simp] theorem extend_coe (f : C(Time,A)) (t : Time) : extend f t.val = f t := by
  simp [extend, Set.projIcc_of_mem zero_le_one t.property]

private theorem extend_hasDerivAt_primitive (f : C(Time,A))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt (extend (primitive f)) (extend f t) t := by
  have c := extend_continuous f
  have d := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  apply d.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
  exact extend_coe (primitive f) (⟨y,Ioo_subset_Icc_self hy⟩ : Time)

private theorem primitive_eq_of_ode (f u : C(Time,A))
    (ode : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (extend u) (extend f t) t) :
    primitive f = u - ContinuousMap.const Time (u zeroTime) := by
  ext t
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
    (extend_continuous u).continuousOn (fun x hx => ode x ⟨hx.1,hx.2.trans_le t.property.2⟩)
    ((extend_continuous f).intervalIntegrable 0 t.val)
  change (∫ x in (0 : ℝ)..t.val, extend f x) =
    u t - u zeroTime
  change (∫ x in (0 : ℝ)..t.val, extend f x) =
    extend u t.val - extend u zeroTime.val at h
  simpa only [extend_coe] using h

theorem solutionVariation_initial (a h : C(Time,A)) :
    solutionVariation a h zeroTime = 0 := by
  simpa [zeroTime] using DFunLike.congr_fun (solutionVariation_integral a h) zeroTime

/-- The inhomogeneous differential equation for the first variation. -/
theorem solutionVariation_hasDerivAt (a h : C(Time,A)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (extend (solutionVariation a h))
      (extend a t * extend (solutionVariation a h) t + extend h t * extend (solution a) t) t := by
  let f := a * solutionVariation a h + h * solution a
  have eq : solutionVariation a h = primitive f := by
    rw [show f = a * solutionVariation a h + h * solution a from rfl, map_add]
    exact solutionVariation_integral a h
  have d := extend_hasDerivAt_primitive f ht
  have d' := d.congr_of_eventuallyEq (Eventually.of_forall fun t => congrArg (fun u => extend u t) eq)
  exact d'

/-- The normalized solution of the variational ODE is unique. -/
theorem solutionVariation_eq_of_ode (a h u : C(Time,A)) (initial : u zeroTime = 0)
    (ode : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (extend u)
      (extend a t * extend u t + extend h t * extend (solution a) t) t) :
    u = solutionVariation a h := by
  have eq : primitive (a * u + h * solution a) = u := by
    have zero_const : ContinuousMap.const Time (0 : A) = 0 := rfl
    simpa [initial,zero_const] using primitive_eq_of_ode (a * u + h * solution a) u ode
  rw [map_add] at eq
  have eq' : u = volterra a u + volterra h (solution a) := eq.symm
  let L : C(Time,A) →L[ℝ] C(Time,A) := 1 - volterra a
  have hL : L u = volterra h (solution a) := by
    change u - volterra a u = volterra h (solution a)
    exact sub_eq_iff_eq_add.mpr (eq'.trans (add_comm _ _))
  have inverse_left := Ring.inverse_mul_cancel L (isUnit_one_sub_volterra a)
  have result : (Ring.inverse L * L) u = solutionVariation a h :=
    congrArg (Ring.inverse L : C(Time,A) →L[ℝ] C(Time,A)) hL
  simpa only [inverse_left, one_apply_eq_self] using! result


/-- Any initial value is transported by right multiplication of the
normalized solution. -/
theorem eq_solution_mul_initial_of_ode (a u : C(Time,A))
    (ode : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (extend u) (extend a t * extend u t) t) :
    u = solution a * ContinuousMap.const Time (u zeroTime) := by
  let w := u - solution a * ContinuousMap.const Time (u zeroTime)
  have initial : w zeroTime = 0 := by simp [w, solution_initial]
  have dw (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (extend w) (extend a t * extend w t + extend (0 : C(Time,A)) t * extend (solution a) t) t := by
    have d := (ode t ht).sub ((solution_hasDerivAt a ht).mul (hasDerivAt_const t (u zeroTime)))
    apply d.congr_deriv
    change _ = extend a t * (extend u t - extend (solution a) t * u zeroTime) +
      0 * extend (solution a) t
    noncomm_ring
  have h := solutionVariation_eq_of_ode a 0 w initial dw
  rw [map_zero] at h
  exact sub_eq_zero.mp h


private def reverseTime (t : Time) : Time :=
  ⟨1 - t.val, sub_nonneg.mpr t.property.2, sub_le_self _ t.property.1⟩

private def reverse (u : C(Time,A)) : C(Time,A) :=
  ⟨fun t => u (reverseTime t), u.continuous.comp
    ((continuous_const.sub continuous_subtype_val).subtype_mk _)⟩

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem extend_reverse_eq (u : C(Time,A)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    extend (reverse u) t = extend u (1 - t) := by
  calc
    extend (reverse u) t = reverse u (⟨t,ht⟩ : Time) := extend_coe (reverse u) ⟨t,ht⟩
    _ = u (reverseTime (⟨t,ht⟩ : Time)) := rfl
    _ = extend u (1 - t) := (extend_coe u (reverseTime (⟨t,ht⟩ : Time))).symm

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem reverse_coeff_reverse (a : C(Time,A)) : -reverse (-reverse a) = a := by
  ext t
  change - -(a (reverseTime (reverseTime t))) = a t
  have ht : reverseTime (reverseTime t) = t := Subtype.ext (by simp [reverseTime])
  rw [ht,neg_neg]

private theorem endpoint_mul_reverse (a : C(Time,A)) :
    solution a endTime * solution (-reverse a) endTime = 1 := by
  let b := -reverse a
  let u := solution b
  let v := reverse u
  have hv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (extend v) (extend a t * extend v t) t := by
    have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
    have dt : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have du0 : HasDerivAt (extend u) (extend b (1 - t) * extend u (1 - t)) (1 - t) :=
      solution_hasDerivAt b ht'
    have du : HasDerivAt (extend u ∘ fun x : ℝ => 1 - x)
        ((-1 : ℝ) • (extend b (1 - t) * extend u (1 - t))) t := du0.scomp t dt
    have near : extend v =ᶠ[𝓝 t] (extend u ∘ fun x => 1 - x) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      exact extend_reverse_eq u (Ioo_subset_Icc_self hx)
    have hCoeff : extend b (1 - t) = -extend a t := by
      change -extend (reverse a) (1 - t) = _
      rw [extend_reverse_eq a (Ioo_subset_Icc_self ht')]
      simp
    apply (du.congr_of_eventuallyEq near).congr_deriv
    rw [hCoeff, show extend v t = extend u (1 - t) from near.self_of_nhds]
    simp
  have h := DFunLike.congr_fun (eq_solution_mul_initial_of_ode a v hv) endTime
  have revEnd : reverseTime endTime = zeroTime := Subtype.ext (by norm_num [reverseTime, endTime, zeroTime])
  have revZero : reverseTime zeroTime = endTime := Subtype.ext (by norm_num [reverseTime, endTime, zeroTime])
  have left : v endTime = 1 := by
    change u (reverseTime endTime) = 1
    rw [revEnd]
    exact solution_initial b
  have right : v zeroTime = u endTime := congrArg u revZero
  change v endTime = solution a endTime * v zeroTime at h
  rw [left,right] at h
  exact h.symm

/-- Transport along the reversed path is the inverse of the endpoint
transport. This works in a noncommutative Banach algebra. -/
theorem isUnit_solution_endTime (a : C(Time,A)) : IsUnit (solution a endTime) := by
  refine ⟨⟨solution a endTime,solution (-reverse a) endTime,endpoint_mul_reverse a,?_⟩,rfl⟩
  simpa only [reverse_coeff_reverse] using endpoint_mul_reverse (-reverse a)

/-- An infinitesimal change of frame gives the boundary variation
of parallel transport. The ODE convention is u' = a*u. -/
theorem solutionVariation_eq_gauge (a h z : C(Time,A))
    (gauge : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (extend z)
      (extend h t + extend a t * extend z t - extend z t * extend a t) t) :
    solutionVariation a h = z * solution a - solution a * ContinuousMap.const Time (z zeroTime) := by
  symm
  refine solutionVariation_eq_of_ode a h _ (by simp [solution_initial]) ?_
  intro t ht
  have d := solution_hasDerivAt a ht
  have derivative := ((gauge t ht).mul d).sub (d.mul (hasDerivAt_const t (z zeroTime)))
  apply derivative.congr_deriv
  change _ = extend a t * (extend z t * extend (solution a) t - extend (solution a) t * z zeroTime) +
    extend h t * extend (solution a) t
  noncomm_ring

/-- Each gauged segment contributes its final and initial infinitesimal
changes of frame to the derivative of its endpoint transport. -/
theorem hasDerivAt_transport_gauge {aFamily : ℝ → C(Time,A)} {h z : C(Time,A)}
    (coefficient : HasDerivAt aFamily h 0)
    (gauge : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (extend z)
      (extend h t + extend (aFamily 0) t * extend z t - extend z t * extend (aFamily 0) t) t) :
    HasDerivAt (fun ε => solution (aFamily ε) endTime)
      (z endTime * solution (aFamily 0) endTime - solution (aFamily 0) endTime * z zeroTime) 0 := by
  have d := (hasFDerivAt_transport (aFamily 0)).comp_hasDerivAt 0 coefficient
  change HasDerivAt _ (solutionVariation (aFamily 0) h endTime) 0 at d
  rw [solutionVariation_eq_gauge (aFamily 0) h z gauge] at d
  exact d

/-- Parallel transport through an ordered list of framed segments.
Later segments act by multiplication on the left. -/
def pathTransport : List C(Time,A) → A
  | [] => 1
  | a :: rest => pathTransport rest * solution a endTime


/-- Gauge variations on consecutive segments with matching endpoint
values of the infinitesimal frame. -/
inductive InfinitesimalGaugePath : A → A → List (ℝ → C(Time,A)) → Prop
  | nil (z : A) : InfinitesimalGaugePath z z []
  | cons {rest : List (ℝ → C(Time,A))} {last : A}
      (a : ℝ → C(Time,A)) (h z : C(Time,A))
      (coefficient : HasDerivAt a h 0)
      (gauge : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (extend z)
        (extend h t + extend (a 0) t * extend z t - extend z t * extend (a 0) t) t)
      (tail : InfinitesimalGaugePath (z endTime) last rest) :
      InfinitesimalGaugePath (z zeroTime) last (a :: rest)

/-- The intermediate frame variations cancel in the product for a path. -/
theorem InfinitesimalGaugePath.hasDerivAt_transport
    {first last : A} {pieces : List (ℝ → C(Time,A))}
    (gauged : InfinitesimalGaugePath first last pieces) :
    HasDerivAt (fun ε => pathTransport (pieces.map fun a => a ε))
      (last * pathTransport (pieces.map fun a => a 0) -
        pathTransport (pieces.map fun a => a 0) * first) 0 := by
  induction gauged with
  | nil z =>
    simpa [pathTransport] using hasDerivAt_const (0 : ℝ) (1 : A)
  | @cons rest last a h z coefficient gauge tail ih =>
    have derivative := ih.mul (hasDerivAt_transport_gauge coefficient gauge)
    apply derivative.congr_deriv
    simp only [List.map_cons,pathTransport]
    noncomm_ring

/-- A common infinitesimal frame on closed loops differentiates the
monodromy representatives by simultaneous conjugation. -/
theorem hasDerivAt_monodromyCoordinates_gauge {m : ℕ}
    (loops : Fin m → List (ℝ → C(Time,A))) (z : A)
    (gauge : ∀ i, InfinitesimalGaugePath z z (loops i)) :
    let hol := fun ε i => pathTransport ((loops i).map fun a => a ε)
    HasDerivAt hol (fun i => z * hol 0 i - hol 0 i * z) 0 := by
  exact hasDerivAt_pi.mpr fun i => (gauge i).hasDerivAt_transport

/-- An analytic or differentiable quotient coordinate invariant under
simultaneous conjugation kills infinitesimal gauge variations of the
monodromy representatives. -/
theorem hasDerivAt_quotientMonodromy_zero_of_gauge {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {m : ℕ}
    (loops : Fin m → List (ℝ → C(Time,A))) (z : A)
    (gauge : ∀ i, InfinitesimalGaugePath z z (loops i))
    (quotient : (Fin m → A) → Y) (Q : (Fin m → A) →L[ℝ] Y)
    (dQuotient : HasFDerivAt quotient Q (fun i => pathTransport ((loops i).map fun a => a 0)))
    (invariant : ∀ᶠ ε : ℝ in 𝓝 0, quotient (fun i => NormedSpace.exp (ε • z) *
        pathTransport ((loops i).map fun a => a 0) * NormedSpace.exp (ε • (-z))) =
      quotient (fun i => pathTransport ((loops i).map fun a => a 0))) :
    HasDerivAt (fun ε => quotient (fun i => pathTransport ((loops i).map fun a => a ε))) 0 0 := by
  let ρ : Fin m → A := fun i => pathTransport ((loops i).map fun a => a 0)
  let w : Fin m → A := fun i => z * ρ i - ρ i * z
  have expDerivative (v : A) : HasDerivAt (fun ε : ℝ => NormedSpace.exp (ε • v)) v 0 := by
    have h := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)).comp_hasDerivAt_of_eq 0
      ((hasDerivAt_id (0 : ℝ)).smul_const v) (by simp)
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.one_apply, one_smul] using h
  let orbit : ℝ → (Fin m → A) := fun ε i =>
    NormedSpace.exp (ε • z) * ρ i * NormedSpace.exp (ε • (-z))
  have orbitDerivative : HasDerivAt orbit w 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    have d := ((expDerivative z).mul (hasDerivAt_const (0 : ℝ) (ρ i))).mul (expDerivative (-z))
    simpa [orbit, w, NormedSpace.exp_zero, sub_eq_add_neg, add_comm] using! d
  have d := dQuotient.comp_hasDerivAt_of_eq 0 orbitDerivative (by
    funext i
    simp [orbit, ρ, NormedSpace.exp_zero])
  have dzero : HasDerivAt (quotient ∘ orbit) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (quotient ρ)).congr_of_eventuallyEq invariant
  have kills : Q w = 0 := d.unique dzero
  have monodromy := hasDerivAt_monodromyCoordinates_gauge loops z gauge
  have deriv := dQuotient.comp_hasDerivAt 0 monodromy
  change HasDerivAt _ (Q w) 0 at deriv
  rw [kills] at deriv
  exact deriv

/-- A finite path of framed segments has analytic endpoint transport
when the coefficients of each segment vary analytically. -/
theorem analyticAt_pathTransport {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} (pieces : List (P → C(Time,A)))
    (coefficients : ∀ segment ∈ pieces, AnalyticAt ℝ segment p) :
    AnalyticAt ℝ (fun q => pathTransport (pieces.map fun segment => segment q)) p := by
  induction pieces with
  | nil =>
    simpa only [List.map_nil,pathTransport] using
      (analyticAt_const : AnalyticAt ℝ (fun _ : P => (1 : A)) p)
  | cons segment rest ih =>
    have hr := ih (fun g hg => coefficients g (List.mem_cons_of_mem _ hg))
    have hSegment := coefficients segment (List.mem_cons_self ..)
    have hEnd := (analyticAt_transport (segment p)).comp (f := segment) hSegment
    exact (hr.contDiffAt.mul hEnd.contDiffAt : ContDiffAt ℝ ω _ p).analyticAt

/-- It suffices to know the analytic dependence of the flat connection
in a norm from which restriction to each path segment is bounded. -/
theorem analyticAt_pathTransport_of_connection {P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : P} {connection : P → E} (analytic : AnalyticAt ℝ connection p)
    (restrict : List (E →L[ℝ] C(Time,A))) :
    AnalyticAt ℝ (fun q => pathTransport (restrict.map fun L => L (connection q))) p := by
  let pieces := restrict.map (fun L : E →L[ℝ] C(Time,A) => (⇑L) ∘ connection)
  have coefficients : ∀ segment ∈ pieces, AnalyticAt ℝ segment p := by
    intro segment h
    obtain ⟨L,_,rfl⟩ := List.mem_map.mp h
    exact (L.contDiff.contDiffAt.comp p analytic.contDiffAt : ContDiffAt ℝ ω _ p).analyticAt
  simpa only [pieces, List.map_map, Function.comp_def] using analyticAt_pathTransport pieces coefficients

/-- Analyticity of matrix monodromy on finitely many fixed framed loops,
using their restrictions from the common flat connection space. -/
theorem analyticAt_monodromyCoordinates {P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : P} {connection : P → E} (analytic : AnalyticAt ℝ connection p)
    {m : ℕ} (loops : Fin m → List (E →L[ℝ] C(Time,A))) :
    AnalyticAt ℝ (fun q i => pathTransport ((loops i).map fun L => L (connection q))) p := by
  have h : ContDiffAt ℝ ω
      (fun q i => pathTransport ((loops i).map fun L => L (connection q))) p :=
    contDiffAt_pi.mpr fun i => (analyticAt_pathTransport_of_connection analytic (loops i)).contDiffAt
  exact h.analyticAt

end NonlinearHodge.PaperGeometry.RelativeHolonomy
