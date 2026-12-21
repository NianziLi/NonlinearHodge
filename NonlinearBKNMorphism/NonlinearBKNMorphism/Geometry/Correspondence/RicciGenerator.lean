import NonlinearBKNMorphism.Geometry.HarmonicMetric.LeviHorizontal
import NonlinearBKNMorphism.Geometry.HarmonicMetric.DetVelocity

/-!
# Infinitesimal log volume of a holomorphic flow

The variation in imaginary time gives a Hamiltonian for the Levi form of
the log density. The complex derivative of the Jacobian determinant
enters both real and imaginary variations and cancels by holomorphy.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace NonlinearBKNMorphism.RicciGenerator
open Subfibrations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

set_option maxHeartbeats 500000

def variation (k : E → ℝ) (Z : E → E) (q : E → ℂ) (z : E) : ℝ :=
  fderiv ℝ k z (Complex.I • Z z) - 2 * (q z).im

theorem variation_smooth {k : E → ℝ} {Z : E → E} {q : E → ℂ} {z : E}
    (hk : ContDiffAt ℝ ∞ k z) (hZ : ContDiffAt ℝ ∞ Z z) (hq : ContDiffAt ℝ ∞ q z) :
    ContDiffAt ℝ ∞ (variation k Z q) z := by
  let J := ContinuousLinearMap.lsmul ℝ ℂ (E := E) Complex.I
  exact ((hk.fderiv_right (m := ∞) (by simp)).clm_apply
    (J.contDiff.contDiffAt.comp z hZ)).sub
      (contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp z hq))

theorem variation_deriv {k : E → ℝ} {Z : E → E} {q : E → ℂ} {z : E}
    (hk : ContDiffAt ℝ ∞ k z) (hZ : DifferentiableAt ℂ Z z)
    (hq : DifferentiableAt ℂ q z)
    (hr : ∀ᶠ y in 𝓝 z, fderiv ℝ k y (Z y) + 2 * (q y).re = 0)
    (a : E) : fderiv ℝ (variation k Z q) z a = levi k z ![Z z,a] := by
  let J := ContinuousLinearMap.lsmul ℝ ℂ (E := E) Complex.I
  let L := fderiv ℂ Z z
  let d := fderiv ℝ (fderiv ℝ k) z
  let M := fderiv ℂ q z
  have dk := ((hk.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have dh := hZ.hasFDerivAt.restrictScalars ℝ
  have du := hq.hasFDerivAt.restrictScalars ℝ
  have h₁ := (dk.clm_apply dh).add
    ((Complex.reCLM.hasFDerivAt.comp z du).const_mul (2 : ℝ))
  have h₂ := (dk.clm_apply (J.hasFDerivAt.comp z dh)).sub
    ((Complex.imCLM.hasFDerivAt.comp z du).const_mul (2 : ℝ))
  have he := h₁.unique ((hasFDerivAt_const (𝕜 := ℝ) (x := z) (0 : ℝ)).congr_of_eventuallyEq hr)
  have r : fderiv ℝ k z (L (Complex.I • a)) + d (Complex.I • a) (Z z) +
      2 * (M (Complex.I • a)).re = 0 := DFunLike.congr_fun he (Complex.I • a)
  have t : fderiv ℝ (variation k Z q) z a =
      fderiv ℝ k z (Complex.I • L a) + d a (Complex.I • Z z) - 2 * (M a).im :=
    DFunLike.congr_fun h₂.fderiv a
  rw [map_smul L,map_smul M,smul_eq_mul,Complex.mul_re,Complex.I_re,
    Complex.I_im,zero_mul,one_mul,zero_sub] at r
  rw [t,levi_apply hk, hk.isSymmSndFDerivAt (by simp) (Z z) _]
  change _ = d a (Complex.I • Z z) - d (Complex.I • a) (Z z)
  linarith only [r]

theorem real_line {F : ℂ → E} {a : E} (h : HasDerivAt F a 0) (d : ℂ) :
    HasDerivAt (fun t : ℝ => F (t • d)) (d • a) 0 := by
  have hd : HasDerivAt (fun t : ℝ => t • d) d 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const d
  exact (h.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hd (by simp)

theorem deriv_log_square {f : ℂ → ℂ} {a : ℂ} (hf : HasDerivAt f a 0)
    (h0 : f 0 = 1) (d : ℂ) :
    HasDerivAt (fun t : ℝ => Real.log (‖f (t • d)‖ ^ 2)) (2 * (d * a).re) 0 := by
  have h := (real_line hf d).norm_sq
  simpa [h0] using h.log (by simp [h0])

theorem deriv_variation {k : E → ℝ} {z : E} (hk : DifferentiableAt ℝ k z)
    {F : ℂ → E} {a : E} (hF : HasDerivAt F a 0) (hF₀ : F 0 = z)
    {g : ℂ → ℂ} {b : ℂ} (hg : HasDerivAt g b 0) (hg₀ : g 0 = 1) (d : ℂ) :
    HasDerivAt (fun t : ℝ => k (F (t • d)) + Real.log (‖g (t • d)‖ ^ 2) - k z)
      (fderiv ℝ k z (d • a) + 2 * (d * b).re) 0 :=
  ((hk.hasFDerivAt.comp_hasDerivAt_of_eq 0 (real_line hF d) (by simp [hF₀])).add
    (deriv_log_square hg hg₀ d)).sub_const (k z)

end NonlinearBKNMorphism.RicciGenerator
