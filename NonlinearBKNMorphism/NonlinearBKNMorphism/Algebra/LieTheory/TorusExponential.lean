import NonlinearBKNMorphism.Algebra.LieTheory.ExponentialPeriods
import NonlinearBKNMorphism.Geometry.HolomorphicConnections.PeriodExponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FunProp

/-! Coordinatewise complex exponentials for the period quotient. We use
the norm-one subgroup of the complex units for the real circle. -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
open NonlinearHodge.PaperGeometry.PeriodCoordinates

namespace ComplexFiberBundle.Algebra.LieGroups.RealCenter

/-- The embedded unit circle in the multiplicative complex group. -/
def unitCircle : Subgroup ℂˣ where
  carrier := {z | ‖(z : ℂ)‖ = 1}
  one_mem' := by change ‖(1 : ℂ)‖ = 1; exact norm_one
  mul_mem' := by
    intro x y hx hy
    change ‖(x : ℂ)‖ = 1 at hx
    change ‖(y : ℂ)‖ = 1 at hy
    change ‖(x : ℂ)*(y : ℂ)‖ = 1
    rw [norm_mul,hx,hy,one_mul]
  inv_mem' := by
    intro x hx
    change ‖(x : ℂ)‖ = 1 at hx
    have e : (x : ℂ) * ((x⁻¹ : ℂˣ) : ℂ) = 1 :=
      congrArg (fun z : ℂˣ => (z : ℂ)) (mul_inv_cancel x)
    have h := congrArg norm e
    rw [norm_mul,hx,one_mul,norm_one] at h
    exact h

def unitValue (z : unitCircle) : ℂ := (z.val : ℂ)

lemma unitValue_injective : Function.Injective unitValue :=
  fun _ _ h => Subtype.ext (Units.ext h)

def circleExp (t : ℝ) : unitCircle :=
  ⟨Units.mk0 (periodExp (t : ℂ)) (by unfold periodExp; exact Complex.exp_ne_zero _),by
    change ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))‖ = 1
    rw [Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]⟩

lemma circleExp_zero : circleExp 0 = 1 := by
  apply unitValue_injective
  change periodExp ((0 : ℝ) : ℂ) = 1
  simp [periodExp]

lemma circleExp_add (t s : ℝ) : circleExp (t+s) = circleExp t * circleExp s := by
  apply unitValue_injective
  change periodExp ((t+s : ℝ) : ℂ) = periodExp (t : ℂ) * periodExp (s : ℂ)
  unfold periodExp
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]

lemma circleExp_eq (t s : ℝ) : circleExp t = circleExp s ↔ ∃ n : ℤ, t = s + n := by
  have he : circleExp t = circleExp s ↔ periodExp (t : ℂ) = periodExp (s : ℂ) :=
    ⟨fun h => congrArg unitValue h,fun h => unitValue_injective h⟩
  rw [he,periodExp_eq_iff]
  apply exists_congr
  intro n
  constructor <;> intro h <;> exact_mod_cast h

def turn (z : ℂ) : ℝ := (Complex.log z).im / (2 * Real.pi)

lemma circleExp_turn (z : unitCircle) : circleExp (turn (unitValue z)) = z := by
  have hn : unitValue z ≠ 0 := z.val.ne_zero
  have hr : (Complex.log (unitValue z)).re = 0 := by
    rw [Complex.log_re,show ‖unitValue z‖ = 1 from z.property,Real.log_one]
  have h : 2 * Real.pi * turn (unitValue z) = (Complex.log (unitValue z)).im := by
    unfold turn
    field_simp [Real.pi_ne_zero]
  have e : 2 * (Real.pi : ℂ) * Complex.I * (turn (unitValue z) : ℂ) = Complex.log (unitValue z) := by
    calc
      _ = ((2 * Real.pi * turn (unitValue z) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      _ = _ := by rw [h]; apply Complex.ext <;> simp [hr]
  apply unitValue_injective
  change Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (turn (unitValue z) : ℂ)) = unitValue z
  rw [e,Complex.exp_log hn]

variable {r : ℕ}

abbrev Torus (r : ℕ) := Fin r → unitCircle

def torusExp (t : Fin r → ℝ) : Torus r := fun i => circleExp (t i)
def values (z : Torus r) : Fin r → ℂ := fun i => unitValue (z i)
def turns (z : Fin r → ℂ) : Fin r → ℝ := fun i => turn (z i)

lemma torusExp_zero : torusExp (0 : Fin r → ℝ) = 1 := funext fun _ => circleExp_zero

lemma torusExp_add (t s : Fin r → ℝ) : torusExp (t+s) = torusExp t * torusExp s :=
  funext fun i => circleExp_add (t i) (s i)

lemma torusExp_turns (z : Torus r) : torusExp (turns (values z)) = z :=
  funext fun i => circleExp_turn (z i)

lemma turns_one : turns (1 : Fin r → ℂ) = 0 := by
  funext i
  change (Complex.log 1).im / (2 * Real.pi) = 0
  simp

lemma torusExp_kernel (t : Fin r → ℝ) : torusExp t = 1 ↔ t ∈ integerPoints r := by
  constructor
  · intro h
    have hi (i : Fin r) : ∃ n : ℤ, t i = n := by
      have e : circleExp (t i) = 1 := congrFun h i
      rw [← circleExp_zero,circleExp_eq] at e
      simpa only [zero_add] using e
    choose k hk using hi
    exact ⟨k,funext fun i => (hk i).symm⟩
  · rintro ⟨k,rfl⟩
    funext i
    change circleExp (k i) = 1
    rw [← circleExp_zero,circleExp_eq]
    exact ⟨k i,(zero_add _).symm⟩

lemma continuous_values : Continuous (values (r := r)) := by
  apply continuous_pi
  intro i
  exact Units.continuous_val.comp (continuous_subtype_val.comp (continuous_apply i))

lemma smooth_turns : ContDiffAt ℝ ∞ (turns (r := r)) 1 := by
  have h : ContDiffAt ℂ ∞ Complex.log 1 := Complex.contDiffAt_log (by simp [Complex.slitPlane])
  have hl : ContDiffAt ℝ ∞ Complex.log 1 := h.restrict_scalars ℝ
  apply contDiffAt_pi.mpr
  intro i
  have hpi : ContDiffAt ℝ ∞ (fun z : Fin r → ℂ => z i) 1 :=
    (ContinuousLinearMap.proj i : (Fin r → ℂ) →L[ℝ] ℂ).contDiff.contDiffAt
  have him : ContDiffAt ℝ ∞ (fun z : Fin r → ℂ => (Complex.log (z i)).im) 1 :=
    Complex.imCLM.contDiff.contDiffAt.comp 1 (smoothChain hl hpi rfl)
  change ContDiffAt ℝ ∞ (fun z : Fin r → ℂ => (Complex.log (z i)).im / (2 * Real.pi)) 1
  simp only [div_eq_mul_inv]
  exact him.mul contDiffAt_const

lemma smooth_torusExp : ContDiff ℝ ∞ (fun t : Fin r → ℝ => values (torusExp t)) := by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ ∞ (fun t : Fin r → ℝ =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t i : ℂ)))
  have h : ContDiff ℝ ∞ (fun z : ℂ =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) := by fun_prop
  exact h.comp (Complex.ofRealCLM.comp
    (ContinuousLinearMap.proj i : (Fin r → ℝ) →L[ℝ] ℝ)).contDiff

private lemma sameFiber {H : Type*} [Group H] {f : (Fin r → ℝ) → H}
    (h : ∀ t s, f (t+s) = f t*f s) (t s : Fin r → ℝ) :
    f t = f s ↔ f (t-s) = 1 := by
  have he : f (t-s)*f s = f t := by rw [← h,sub_add_cancel]
  constructor
  · intro e
    exact mul_right_cancel (show f (t-s)*f s = 1*f s by rw [he,e,one_mul])
  · intro e; rw [← he,e,one_mul]

/-- Descent of a surjective homomorphism whose periods are exactly the
integer coordinate vectors. -/
theorem torusDescent {H : Type*} [Group H] (f : (Fin r → ℝ) → H)
    (f0 : f 0 = 1) (ha : ∀ t s, f (t+s) = f t*f s)
    (hs : Function.Surjective f) (hk : ∀ t, f t = 1 ↔ t ∈ integerPoints r) :
    ∃ θ : Torus r ≃* H, ∀ t, θ (torusExp t) = f t := by
  have eq (t s : Fin r → ℝ) : f t = f s ↔ torusExp t = torusExp s := by
    rw [sameFiber ha,sameFiber torusExp_add,hk,torusExp_kernel]
  let g (z : Torus r) := f (turns (values z))
  have ge (t : Fin r → ℝ) : g (torusExp t) = f t :=
    (eq _ _).mpr (torusExp_turns _)
  have gm (x y : Torus r) : g (x*y) = g x*g y := by
    let t := turns (values x)
    let s := turns (values y)
    have h := ge (t+s)
    rw [torusExp_add,show torusExp t = x from torusExp_turns x,
      show torusExp s = y from torusExp_turns y,ha] at h
    exact h
  let q : Torus r →* H :=
    { toFun := g
      map_one' := by simpa only [torusExp_zero,f0] using ge 0
      map_mul' := gm }
  have hi : Function.Injective q := by
    intro x y h
    have he := (eq (turns (values x)) (turns (values y))).mp h
    simpa only [torusExp_turns] using he
  have onto : Function.Surjective q := by
    intro y
    obtain ⟨t,rfl⟩ := hs y
    exact ⟨torusExp t,ge t⟩
  exact ⟨MulEquiv.ofBijective q ⟨hi,onto⟩,ge⟩

end ComplexFiberBundle.Algebra.LieGroups.RealCenter
end
