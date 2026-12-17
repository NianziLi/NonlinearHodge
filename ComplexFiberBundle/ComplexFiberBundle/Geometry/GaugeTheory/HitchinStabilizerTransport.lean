import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinAnalyticHolonomy
import Mathlib.Analysis.ODE.Gronwall

/-! # Linear stabilizers and parallel transport -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The solution satisfies its ODE at the initial endpoint using the
right derivative. -/
theorem solution_hasDerivWithinAt_right (a : C(Time,A)) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (extend (solution a)) (extend a t * extend (solution a) t) (Ici t) t := by
  let rhs := extend (a * solution a)
  have continuousRhs : Continuous rhs := (a * solution a).continuous.comp continuous_projIcc
  have h := intervalIntegral.integral_hasDerivAt_right
    (continuousRhs.intervalIntegrable 0 t)
    continuousRhs.aestronglyMeasurable.stronglyMeasurableAtFilter continuousRhs.continuousAt
  apply ((HasDerivAt.const_add 1 h).hasDerivWithinAt).congr_of_eventuallyEq
  · filter_upwards [Icc_mem_nhdsGE_of_mem ht] with y hy
    simpa only [extend_coe (solution a) ⟨y,hy⟩] using!
      DFunLike.congr_fun (solution_integral a) (⟨y,hy⟩ : Time)
  · exact extend_coe (solution a) ⟨t,mem_Icc_of_Ico ht⟩ |>.trans
      (DFunLike.congr_fun (solution_integral a) (⟨t,mem_Icc_of_Ico ht⟩ : Time))

private def scaledTime (r s : Time) : Time :=
  ⟨r.val * s.val, mul_nonneg r.property.1 s.property.1,
    (mul_le_of_le_one_right r.property.1 s.property.2).trans r.property.2⟩

private theorem scaledTime_continuous (r : Time) : Continuous (scaledTime r) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

/-- Parallel transport is invertible at each time, by rescaling the
initial segment to the unit interval. -/
theorem isUnit_solution (a : C(Time,A)) (r : Time) : IsUnit (solution a r) := by
  by_cases hr : r.val = 0
  · rw [show r = zeroTime from Subtype.ext hr, solution_initial]
    exact isUnit_one
  let rescale : C(Time,Time) := ⟨scaledTime r,scaledTime_continuous r⟩
  let u := (solution a).comp rescale
  let b := r.val • a.comp rescale
  have initial : u zeroTime = 1 := by
    have h : scaledTime r zeroTime = zeroTime := Subtype.ext (mul_zero _)
    exact (congrArg (solution a) h).trans (solution_initial a)
  have ode (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (extend u) (extend b t * extend u t) t := by
    have scaled (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : r.val * s ∈ Ioo (0 : ℝ) 1 := by
      have positive := lt_of_le_of_ne r.property.1 (Ne.symm hr)
      exact ⟨mul_pos positive hs.1, (mul_lt_of_lt_one_right positive hs.2).trans_le r.property.2⟩
    have linear : HasDerivAt (fun s : ℝ => r.val * s) r.val t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul r.val
    have d := (solution_hasDerivAt a (scaled t ht)).scomp t linear
    have near : extend u =ᶠ[𝓝 t] (extend (solution a) ∘ fun s : ℝ => r.val * s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      change extend u s = extend (solution a) (r.val * s)
      rw [extend_coe u ⟨s,Ioo_subset_Icc_self hs⟩,
        show r.val * s = (scaledTime r ⟨s,Ioo_subset_Icc_self hs⟩).val from rfl,
        extend_coe]
      rfl
    refine (d.congr_of_eventuallyEq near).congr_deriv ?_
    let s : Time := ⟨t,Ioo_subset_Icc_self ht⟩
    rw [extend_coe b s, extend_coe u s]
    change r.val • (extend a (r.val * t) * extend (solution a) (r.val * t)) =
      (r.val • a (scaledTime r s)) * solution a (scaledTime r s)
    rw [show r.val * t = (scaledTime r s).val from rfl, extend_coe, extend_coe, smul_mul_assoc]
  have eq := DFunLike.congr_fun (solution_eq_of_ode b u initial ode) endTime
  have last : scaledTime r endTime = r := Subtype.ext (mul_one _)
  change solution a (scaledTime r endTime) = solution b endTime at eq
  rw [last] at eq
  rw [eq]
  exact isUnit_solution_endTime b

section Representation

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A linear representation of the invertible elements, with a
differentiable extension in the ambient algebra at all units.
Tensor representations are natural sources of these data. -/
structure SmoothUnitRepresentation (A W : Type*) [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] where
  action : A → W →L[ℝ] W
  action_one : action 1 = 1
  action_mul : ∀ g h : Aˣ, action (↑(g * h) : A) = action (g : A) * action (h : A)
  differentiable : ∀ g : Aˣ, DifferentiableAt ℝ action (g : A)

namespace SmoothUnitRepresentation

variable (R : SmoothUnitRepresentation A W)

def infinitesimal : A →L[ℝ] (W →L[ℝ] W) := fderiv ℝ R.action 1

/-- The structure group fixing a specified tensor or vector. -/
def stabilizer (w : W) : Subgroup Aˣ where
  carrier := {g | R.action (g : A) w = w}
  one_mem' := by simp [R.action_one]
  mul_mem' := by
    intro g h hg hh
    change R.action (g : A) w = w at hg
    change R.action (h : A) w = w at hh
    change R.action (↑(g * h) : A) w = w
    rw [R.action_mul, ContinuousLinearMap.mul_apply, hh, hg]
  inv_mem' := by
    intro g hg
    change R.action (g : A) w = w at hg
    change R.action (↑g⁻¹ : A) w = w
    have h := congrArg (fun v => v w) (R.action_mul g⁻¹ g)
    rw [inv_mul_cancel, Units.val_one, R.action_one] at h
    change (1 : W →L[ℝ] W) w = (R.action (↑g⁻¹ : A) * R.action (g : A)) w at h
    rw [ContinuousLinearMap.one_apply, ContinuousLinearMap.mul_apply, hg] at h
    exact h.symm

/-- The infinitesimal stabilizer in the ambient matrix algebra. -/
def stabilizerLie (w : W) : Submodule ℝ A :=
  LinearMap.ker ((ContinuousLinearMap.apply ℝ W w).comp R.infinitesimal).toLinearMap

omit [CompleteSpace A] in
@[simp] theorem mem_stabilizerLie (w : W) (a : A) :
    a ∈ R.stabilizerLie w ↔ R.infinitesimal a w = 0 := Iff.rfl

/-- Differentiate the representation after left and right
translation from the identity. -/
theorem fderiv_action_translate (g h : Aˣ) (a : A) :
    fderiv ℝ R.action (↑(g * h) : A) ((g : A) * a * (h : A)) =
      R.action (g : A) * R.infinitesimal a * R.action (h : A) := by
  let path := fun t : ℝ => 1 + t • a
  have dPath : HasDerivAt path a 0 := by
    simpa only [one_smul] using! HasDerivAt.const_add 1 ((hasDerivAt_id (0 : ℝ)).smul_const a)
  have base : path 0 = 1 := by simp [path]
  have dAtOne : HasFDerivAt R.action R.infinitesimal (path 0) := by
    rw [base]
    exact (R.differentiable 1).hasFDerivAt
  have d₁ := dAtOne.comp_hasDerivAt 0 dPath
  have dTranslate : HasDerivAt (fun t => (g : A) * path t * (h : A)) ((g : A) * a * (h : A)) 0 := by
    simpa only [zero_mul,mul_zero,zero_add,add_zero] using!
      (((hasDerivAt_const (0 : ℝ) (g : A)).mul dPath).mul (hasDerivAt_const (0 : ℝ) (h : A)))
  have dAtProduct : HasFDerivAt R.action (fderiv ℝ R.action (↑(g * h) : A))
      ((g : A) * path 0 * (h : A)) := by
    rw [base,mul_one,← Units.val_mul]
    exact (R.differentiable (g * h)).hasFDerivAt
  have d₂ := dAtProduct.comp_hasDerivAt 0 dTranslate
  have near : (R.action ∘ fun t => (g : A) * path t * (h : A)) =ᶠ[𝓝 0]
      fun t => R.action (g : A) * (R.action ∘ path) t * R.action (h : A) := by
    have units : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (path t) :=
      dPath.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds (base.symm ▸ isUnit_one))
    filter_upwards [units] with t ht
    change R.action ((g : A) * path t * (h : A)) =
      R.action (g : A) * R.action (path t) * R.action (h : A)
    rw [← ht.unit_spec, ← Units.val_mul, ← Units.val_mul, R.action_mul, R.action_mul]
  have d₃ := (((hasDerivAt_const (0 : ℝ) (R.action (g : A))).mul d₁).mul
    (hasDerivAt_const (0 : ℝ) (R.action (h : A))))
  simpa only [zero_mul,mul_zero,zero_add,add_zero] using
    d₂.unique (d₃.congr_of_eventuallyEq near)

/-- A Lie-algebra-valued coefficient preserves the fixed tensor
along the entire matrix transport ODE. -/
theorem solution_mem_stabilizer {w : W} (a : C(Time,A))
    (ha : ∀ t, a t ∈ R.stabilizerLie w) (t : Time) :
    (isUnit_solution a t).unit ∈ R.stabilizer w := by
  let u := extend (solution a)
  let coeff (s : ℝ) := R.infinitesimal (extend a s)
  let difference (s : ℝ) := R.action (u s) w - w
  have unitAt (s : ℝ) : IsUnit (u s) :=
    isUnit_solution a (projIcc 0 1 zero_le_one s)
  have annihilates (s : ℝ) : coeff s w = 0 :=
    (R.mem_stabilizerLie _ _).1 (ha (projIcc 0 1 zero_le_one s))
  have atUnit (s : ℝ) : DifferentiableAt ℝ R.action (u s) := by
    rw [← (unitAt s).unit_spec]
    exact R.differentiable (unitAt s).unit
  have continuousDifference : Continuous difference := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (((ContinuousLinearMap.apply ℝ W w).continuous.continuousAt.comp
      ((atUnit s).continuousAt.comp ((solution a).continuous.comp
        continuous_projIcc).continuousAt))).sub continuousAt_const
  have ode (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt difference (coeff s (difference s)) (Ici s) s := by
    have uDeriv := solution_hasDerivWithinAt_right a hs
    have d := (atUnit s).hasFDerivAt.comp_hasDerivWithinAt s uDeriv
    have dEval := (ContinuousLinearMap.apply ℝ W w).hasFDerivAt.comp_hasDerivWithinAt s d
    refine (dEval.sub_const w).congr_deriv ?_
    have product := R.fderiv_action_translate 1 (unitAt s).unit (extend a s)
    rw [one_mul, (unitAt s).unit_spec, Units.val_one, one_mul, R.action_one, one_mul] at product
    change (fderiv ℝ R.action (u s) (extend a s * u s)) w = _
    rw [product, ContinuousLinearMap.mul_apply]
    change coeff s (R.action (u s) w) = coeff s (R.action (u s) w - w)
    rw [map_sub, annihilates, sub_zero]
  have initial : difference 0 = 0 := by
    change R.action (extend (solution a) zeroTime.val) w - w = 0
    rw [extend_coe, solution_initial, R.action_one, ContinuousLinearMap.one_apply, sub_self]
  have bound (s : ℝ) : ‖coeff s (difference s)‖ ≤
      (‖R.infinitesimal‖ * ‖a‖) * ‖difference s‖ + 0 := by
    rw [add_zero]
    apply ((coeff s).le_opNorm (difference s)).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (R.infinitesimal.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm a _) (norm_nonneg _))
  have zeroBound := norm_le_gronwallBound_of_norm_deriv_right_le
    continuousDifference.continuousOn ode (by simp [initial] : ‖difference 0‖ ≤ 0)
    (fun s _ => bound s) t.val t.property
  rw [gronwallBound_ε0_δ0, norm_le_zero_iff] at zeroBound
  change R.action (↑(isUnit_solution a t).unit : A) w = w
  rw [IsUnit.unit_spec]
  have eq : R.action (extend (solution a) t.val) w = w := sub_eq_zero.mp zeroBound
  rwa [extend_coe] at eq

/-- The stabilizer acts on its infinitesimal stabilizer by conjugation. -/
theorem conjugate_mem_stabilizerLie {w : W} {g : Aˣ} (hg : g ∈ R.stabilizer w)
    {a : A} (ha : a ∈ R.stabilizerLie w) :
    (g : A) * a * (↑g⁻¹ : A) ∈ R.stabilizerLie w := by
  have hInv : R.action (↑g⁻¹ : A) w = w := (R.stabilizer w).inv_mem hg
  have h := R.fderiv_action_translate g g⁻¹ a
  rw [mul_inv_cancel, Units.val_one] at h
  rw [R.mem_stabilizerLie]
  change (fderiv ℝ R.action 1 ((g : A) * a * (↑g⁻¹ : A))) w = 0
  rw [h, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hInv,
    (R.mem_stabilizerLie w a).1 ha, map_zero]

omit [CompleteSpace A] in
/-- The right-translated derivative of a curve in the stabilizer
belongs to its infinitesimal stabilizer. -/
theorem rightDerivative_mem_stabilizerLie {w : W} {u : ℝ → Aˣ} {d : A}
    (dCurve : HasDerivAt (fun s => (u s : A)) d 0)
    (mem : ∀ᶠ s : ℝ in 𝓝 0, u s ∈ R.stabilizer w) :
    d * (↑(u 0)⁻¹ : A) ∈ R.stabilizerLie w := by
  let normalized s := (u s : A) * (↑(u 0)⁻¹ : A)
  have atOne : normalized 0 = 1 := by
    change (u 0 : A) * (↑(u 0)⁻¹ : A) = 1
    rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
  have dNormalized : HasDerivAt normalized (d * (↑(u 0)⁻¹ : A)) 0 := by
    simpa only [mul_zero,add_zero] using! dCurve.mul (hasDerivAt_const (0 : ℝ) (↑(u 0)⁻¹ : A))
  have dAtOne : HasFDerivAt R.action R.infinitesimal (normalized 0) := by
    rw [atOne]
    exact (R.differentiable 1).hasFDerivAt
  have dAction := dAtOne.comp_hasDerivAt 0 dNormalized
  have dTensor := (ContinuousLinearMap.apply ℝ W w).hasFDerivAt.comp_hasDerivAt 0 dAction
  have constant : (fun _ : ℝ => w) =ᶠ[𝓝 0] (ContinuousLinearMap.apply ℝ W w) ∘ R.action ∘ normalized := by
    filter_upwards [mem] with s hs
    exact ((R.stabilizer w).mul_mem hs ((R.stabilizer w).inv_mem mem.self_of_nhds)).symm
  exact (R.mem_stabilizerLie _ _).2
    ((dTensor.congr_of_eventuallyEq constant).unique (hasDerivAt_const (0 : ℝ) w))

/-- The exponential of an infinitesimal stabilizer element is a
matrix of the stabilizer group. It is the constant-coefficient transport. -/
theorem exists_stabilizer_eq_exp {w : W} {a : A} (ha : a ∈ R.stabilizerLie w) :
    ∃ g ∈ R.stabilizer w, (g : A) = NormedSpace.exp a := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  let coeff := ContinuousMap.const Time a
  let u : C(Time,A) :=
    ⟨fun t => NormedSpace.exp (t.val • a),
      (NormedSpace.exp_continuous.comp
        (continuous_subtype_val.smul continuous_const))⟩
  have initial : u zeroTime = 1 := by
    change NormedSpace.exp ((0 : ℝ) • a) = 1
    rw [zero_smul, NormedSpace.exp_zero]
  have ode (t : ℝ) (ht : t ∈ Ioo 0 1) :
      HasDerivAt (extend u) (extend coeff t * extend u t) t := by
    let τ : Time := ⟨t,Ioo_subset_Icc_self ht⟩
    rw [extend_coe coeff τ, extend_coe u τ]
    have d : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • a))
        (a * NormedSpace.exp (t • a)) t := hasDerivAt_exp_smul_const' a t
    apply d.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact extend_coe u ⟨r,Ioo_subset_Icc_self hr⟩
  have last := DFunLike.congr_fun (solution_eq_of_ode coeff u initial ode) endTime
  have mem := R.solution_mem_stabilizer coeff (fun _ => ha) endTime
  refine ⟨_,mem,?_⟩
  rw [IsUnit.unit_spec, ← last]
  change NormedSpace.exp ((1 : ℝ) • a) = _
  rw [one_smul]

/-- The infinitesimal stabilizer consists exactly of velocities of
curves through the identity in the actual stabilizer group. -/
theorem mem_stabilizerLie_iff_curve (w : W) (a : A) :
    a ∈ R.stabilizerLie w ↔
      ∃ u : ℝ → Aˣ, u 0 = 1 ∧ (∀ t, u t ∈ R.stabilizer w) ∧
        HasDerivAt (fun t => (u t : A)) a 0 := by
  constructor
  · intro ha
    have ex (t : ℝ) := R.exists_stabilizer_eq_exp ((R.stabilizerLie w).smul_mem t ha)
    let u (t : ℝ) := (ex t).choose
    have value (t : ℝ) : (u t : A) = NormedSpace.exp (t • a) := (ex t).choose_spec.2
    refine ⟨u,?_,fun t => (ex t).choose_spec.1,?_⟩
    · apply Units.ext
      rw [value, zero_smul, NormedSpace.exp_zero, Units.val_one]
    · have d := hasDerivAt_exp_smul_const a (0 : ℝ)
      rw [zero_smul, NormedSpace.exp_zero, one_mul] at d
      exact d.congr_of_eventuallyEq (Eventually.of_forall value)
  · rintro ⟨u,hu,hmem,d⟩
    have h := R.rightDerivative_mem_stabilizerLie d (Eventually.of_forall hmem)
    simpa only [hu,inv_one,Units.val_one,mul_one] using h

end SmoothUnitRepresentation
end Representation

end NonlinearHodge.PaperGeometry.RelativeHolonomy
