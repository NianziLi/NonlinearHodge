import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# A holomorphic elementary modification on a square elliptic curve

The two lattice generators act on the universal cover by the matrix
below and by the identity.  For nonzero parameter the change from modified to
split coordinates diagonalizes the transition.  The transition is regular at the origin, where it
is the identity.  Unitarizing a nonzero multiplier uses a holomorphic
gauge on the universal cover for each fixed parameter.
-/

noncomputable section
open Set Filter Topology Complex
open scoped ComplexConjugate

namespace NonlinearBKNMorphism.Polarized.Jumping.Lattice

set_option maxHeartbeats 600000

def plus (t : ℂ) := 1 + I * t^2
def minus (t : ℂ) := 1 - I * t^2
def domain : Set ℂ := {t | plus t ≠ 0 ∧ minus t ≠ 0}
def a (t : ℂ) := plus t / minus t
def b (t : ℂ) := minus t / plus t
def c (t : ℂ) := 4 * I * t / (plus t * minus t)

def transition (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![b t, 0; c t, a t]

theorem real_mem (t : ℝ) : (t : ℂ) ∈ domain := by
  constructor <;> intro h <;> have e := congrArg Complex.re h <;>
    simp [plus,minus,← Complex.ofReal_pow] at e

theorem open_domain : IsOpen domain :=
  (isOpen_ne_fun (show Continuous plus by unfold plus; fun_prop) continuous_const).inter
    (isOpen_ne_fun (show Continuous minus by unfold minus; fun_prop) continuous_const)

theorem holomorphic {t : ℂ} (h : t ∈ domain) :
    DifferentiableAt ℂ a t ∧ DifferentiableAt ℂ b t ∧ DifferentiableAt ℂ c t := by
  have hp : DifferentiableAt ℂ plus t := by unfold plus; fun_prop
  have hm : DifferentiableAt ℂ minus t := by unfold minus; fun_prop
  exact ⟨hp.div hm h.2,hm.div hp h.1,
    (show DifferentiableAt ℂ (fun x => 4 * I * x) t by fun_prop).div
      (hp.mul hm) (mul_ne_zero h.1 h.2)⟩

theorem ab {t : ℂ} (h : t ∈ domain) : a t * b t = 1 := by
  unfold a b
  field_simp [h.1,h.2]

theorem determinant {t : ℂ} (h : t ∈ domain) : (transition t).det = 1 := by
  rw [transition,Matrix.det_fin_two_of,zero_mul,sub_zero,mul_comm,ab h]

theorem special : transition 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transition,a,b,c,plus,minus]

theorem difference {t : ℂ} (h : t ∈ domain) : a t - b t = t * c t := by
  unfold a b c
  field_simp [h.1,h.2]
  unfold plus minus
  ring

theorem distinct {t : ℂ} (h : t ∈ domain) (ht : t ≠ 0) : a t ≠ b t := by
  rw [← sub_ne_zero,difference h]
  exact mul_ne_zero ht (div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) ht) (mul_ne_zero h.1 h.2))

theorem unitary (t : ℝ) : ‖a t‖ = 1 ∧ ‖b t‖ = 1 := by
  have he : conj (plus t) = minus t := by simp [plus,minus,sub_eq_add_neg]
  have hn : ‖plus t‖ = ‖minus t‖ := by rw [← he,norm_conj]
  have hp := norm_ne_zero_iff.mpr (real_mem t).1
  simp only [a,b,norm_div,← hn,div_self hp,and_self]

def split (t : ℂ) (x : ℂ × ℂ) := (x.1 + t*x.2,x.1)

theorem split_bijective {t : ℂ} (ht : t ≠ 0) : Function.Bijective (split t) := by
  let u := fun x : ℂ × ℂ => (x.2,(x.1 - x.2)/t)
  have h₁ : Function.LeftInverse u (split t) := by
    rintro ⟨x,y⟩
    simp [split,u,ht]
  have h₂ : Function.RightInverse u (split t) := by
    rintro ⟨x,y⟩
    simp [split,u,mul_div_cancel₀ _ ht]
  exact ⟨h₁.injective,h₂.surjective⟩

theorem diagonalize {t : ℂ} (h : t ∈ domain) (x y : ℂ) :
    split t (b t*x,c t*x + a t*y) =
      (a t*(split t (x,y)).1,b t*(split t (x,y)).2) := by
  simp only [split,Prod.mk.injEq,and_true]
  linear_combination -x * difference h

/-- If a line has multipliers (m,1) for periods (1,i), multiplying
coordinates by the gauge changes both multipliers to unit complex numbers. -/
def gauge (m z : ℂ) := Complex.exp (-(Real.log ‖m‖ : ℂ) * z)

theorem unitarize {m : ℂ} (hm : m ≠ 0) :
    Differentiable ℂ (gauge m) ∧ (∀ z, gauge m z ≠ 0) ∧
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      (∀ z, gauge m (z+1) * m = u * gauge m z) ∧
      (∀ z, gauge m (z+I) = v * gauge m z) := by
  refine ⟨by unfold gauge; fun_prop,fun _ => Complex.exp_ne_zero _,
    gauge m 1 * m,gauge m I,?_,?_,?_,?_⟩
  · rw [norm_mul,gauge,mul_one,Complex.norm_exp,neg_re,ofReal_re,Real.exp_neg,
      Real.exp_log (norm_pos_iff.mpr hm),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]
  · simp [gauge,Complex.norm_exp]
  · intro z
    unfold gauge
    rw [mul_add,Complex.exp_add]
    ring
  · intro z
    unfold gauge
    rw [mul_add,Complex.exp_add,mul_comm]

end NonlinearBKNMorphism.Polarized.Jumping.Lattice

