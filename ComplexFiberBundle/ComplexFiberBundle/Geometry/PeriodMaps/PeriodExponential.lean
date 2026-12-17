import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring

/-! # Exponential coordinates modulo integer translations -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates

open Complex

private def factor : ℂ := 2 * (Real.pi : ℂ) * I

private theorem factor_ne_zero : factor ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero

def periodExp (z : ℂ) : ℂ := Complex.exp (factor * z)

theorem periodExp_eq_iff (z w : ℂ) :
    periodExp z = periodExp w ↔ ∃ n : ℤ, z = w + n := by
  rw [periodExp, periodExp, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, mul_left_cancel₀ factor_ne_zero ?_⟩
    change factor * z = factor * (w + (n : ℂ))
    rw [hn]
    change factor * w + (n : ℂ) * factor = _
    ring
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    change factor * (w + (n : ℂ)) = factor * w + (n : ℂ) * factor
    ring

/-- The quotient relation for a period coordinate. -/
def integerTranslations : Setoid ℂ where
  r z w := periodExp z = periodExp w
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- As a map of underlying spaces, the exponential identifies the quotient
by integer translations with the punctured complex line. -/
def expQuotientEquiv : Quotient integerTranslations ≃ ℂˣ :=
  Equiv.ofBijective (Quotient.lift
    (fun z => Units.mk0 (periodExp z) (Complex.exp_ne_zero _))
    (by intro z w eq; exact Units.ext eq)) (by
      constructor
      · intro z w h
        induction z using Quotient.inductionOn
        induction w using Quotient.inductionOn
        exact Quotient.sound (congrArg Units.val h)
      · intro w
        refine ⟨Quotient.mk _ (Complex.log w.val / factor), ?_⟩
        apply Units.ext
        change Complex.exp (factor * (Complex.log w.val / factor)) = w.val
        rw [mul_comm, div_mul_cancel₀ _ factor_ne_zero, Complex.exp_log w.ne_zero])

end NonlinearHodge.PaperGeometry.PeriodCoordinates
