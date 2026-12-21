import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Entire additive and multiplicative characters of the complex line

Zero derivatives of the normalized characters determine their exact
forms. The nonconstant multiplicative characters attain every nonzero
complex value.
-/

noncomputable section

namespace NonlinearBKNMorphism.Examples.EllipticSections.AffineRadical


theorem additive_linear {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hadd : ∀ z w, f (z+w) = f z + f w) :
    ∃ a : ℂ, ∀ z, f z = a*z := by
  let a := deriv f 0
  have hd (z : ℂ) : HasDerivAt f a z := by
    have h0 : HasDerivAt f a (z-z) := by rw [sub_self]; exact (hf 0).hasDerivAt
    have h := (h0.comp (h := fun x => x-z) z ((hasDerivAt_id' z).sub_const z)).const_add (f z)
    simpa only [Function.comp_def, ← hadd, add_sub_cancel, mul_one] using h
  have hd' (z : ℂ) : HasDerivAt (fun z => f z - a*z) 0 z := by
    have h := (hd z).sub ((hasDerivAt_id' z).const_mul a)
    rw [mul_one,sub_self] at h
    exact h
  have hc := is_const_of_deriv_eq_zero (fun z => (hd' z).differentiableAt)
    (fun z => (hd' z).deriv)
  have h0 : f 0 = 0 := by simpa using (hadd 0 0).symm
  exact ⟨a,fun z => sub_eq_zero.mp (by simpa [h0] using hc z 0)⟩

theorem multiplicative_exponential {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h1 : f 0 = 1) (hmul : ∀ z w, f (z+w) = f z * f w) :
    ∃ a : ℂ, ∀ z, f z = Complex.exp (a*z) := by
  let a := deriv f 0
  have hd (z : ℂ) : HasDerivAt f (f z * a) z := by
    have h0 : HasDerivAt f a (z-z) := by rw [sub_self]; exact (hf 0).hasDerivAt
    have h := (h0.comp (h := fun x => x-z) z ((hasDerivAt_id' z).sub_const z)).const_mul (f z)
    simpa only [Function.comp_def, ← hmul, add_sub_cancel, mul_one] using h
  have hd' (z : ℂ) : HasDerivAt (fun z => f z * Complex.exp (-(a*z))) 0 z := by
    convert (hd z).mul (((hasDerivAt_id' z).const_mul a).neg.cexp) using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun z => (hd' z).differentiableAt)
    (fun z => (hd' z).deriv)
  refine ⟨a,fun z => ?_⟩
  have he : f z * (Complex.exp (a*z))⁻¹ = 1 := by
    simpa [h1,Complex.exp_neg] using hc z 0
  exact (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).mp he

theorem multiplicative_surjective {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h1 : f 0 = 1) (hmul : ∀ z w, f (z+w) = f z * f w)
    (hne : ¬ ∀ z, f z = 1) (b : ℂ) (hb : b ≠ 0) :
    ∃ z, f z = b := by
  obtain ⟨a,ha⟩ := multiplicative_exponential hf h1 hmul
  have h : a ≠ 0 := fun e => hne (fun z => by rw [ha,e,zero_mul,Complex.exp_zero])
  exact ⟨Complex.log b / a, by rw [ha,mul_div_cancel₀ _ h,Complex.exp_log hb]⟩

end NonlinearBKNMorphism.Examples.EllipticSections.AffineRadical
