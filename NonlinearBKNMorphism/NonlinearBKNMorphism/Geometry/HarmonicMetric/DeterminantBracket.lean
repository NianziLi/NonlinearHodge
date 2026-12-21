import NonlinearBKNMorphism.Geometry.HarmonicMetric.LeviCurvature

/-!
# The determinant action on a bracket of infinitesimal isometries

For fiberwise holomorphic vertical fields preserving the volume
density, the real rate of the log weight is minus twice the real
divergence. Differentiating in a rotated vertical direction relates
the imaginary divergence of their bracket to the Levi form.
-/

noncomputable section
namespace NonlinearBKNMorphism.HarmonicMetric.VerticalDet

open Filter Subfibrations
open scoped ContDiff Topology

variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ E]

set_option maxHeartbeats 850000

variable {F G : B × E → E} {k : B × E → ℝ} {y : B × E}

def realDiv : (B × E →L[ℝ] E) →L[ℝ] ℝ :=
  Complex.reCLM.comp (((DetMetric.detD E).restrictScalars ℝ).comp verticalJet)

/-- Local conditions on a vertical field preserving the density exp k. -/
structure PreservesVolume (k : B × E → ℝ) (F : B × E → E) (y : B × E) : Prop where
  smooth : ContDiffAt ℝ ∞ F y
  hol : ∀ᶠ p in 𝓝 y, DifferentiableAt ℂ (fun z => F (p.1,z)) p.2
  rate : ∀ᶠ p in 𝓝 y, fderiv ℝ k p (0,F p) = -2 * realDiv (fderiv ℝ F p)

namespace PreservesVolume

variable (h : PreservesVolume k F y)

include h in
theorem cr (b : E) :
    ∀ᶠ p in 𝓝 y, fderiv ℝ F p (0,Complex.I • b) = Complex.I • fderiv ℝ F p (0,b) := by
  filter_upwards [h.hol, (h.smooth.of_le (m := 1) (by simp)).eventually (by simp)]
    with p hh hd
  have e := vertical_read (hd.differentiableAt one_ne_zero) hh
  rw [e,e,map_smul]

include h in
theorem second (b : E) (v : B × E) :
    fderiv ℝ (fderiv ℝ F) y (0,Complex.I • b) v =
      Complex.I • fderiv ℝ (fderiv ℝ F) y (0,b) v := by
  have dk := ((h.smooth.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have d (u : E) := dk.clm_apply (hasFDerivAt_const (𝕜 := ℝ) ((0:B),u) y)
  have eq := (d (Complex.I • b)).unique
    (((d b).const_smul Complex.I).congr_of_eventuallyEq (h.cr b))
  rw [h.smooth.isSymmSndFDerivAt (by simp) _ v,h.smooth.isSymmSndFDerivAt (by simp) (0,b) v]
  have ev := DFunLike.congr_fun eq v
  change fderiv ℝ F y 0 + fderiv ℝ (fderiv ℝ F) y v (0,Complex.I • b) =
    Complex.I • (fderiv ℝ F y 0 + fderiv ℝ (fderiv ℝ F) y v (0,b)) at ev
  simpa only [map_zero,zero_add] using ev

include h in
theorem second_div (b : E) :
    realDiv (fderiv ℝ (fderiv ℝ F) y (0,Complex.I • b)) =
      -imaginaryDiv (fderiv ℝ (fderiv ℝ F) y (0,b)) := by
  have he : fderiv ℝ (fderiv ℝ F) y (0,Complex.I • b) =
      Complex.I • fderiv ℝ (fderiv ℝ F) y (0,b) := ContinuousLinearMap.ext (h.second b)
  have hI (T : B × E →L[ℝ] E) : verticalJet (Complex.I • T) = Complex.I • verticalJet T := by
    ext z
    change (2 : ℂ)⁻¹ • (Complex.I • T (0,z) - Complex.I • Complex.I • T (0,Complex.I • z)) =
      Complex.I • (2 : ℂ)⁻¹ • (T (0,z) - Complex.I • T (0,Complex.I • z))
    rw [← smul_sub,smul_comm]
  rw [he]
  change (DetMetric.detD E (verticalJet (Complex.I • _))).re = -(DetMetric.detD E _).im
  rw [hI,map_smul,smul_eq_mul]
  simp

include h in
theorem rotated_rate (hk : ContDiffAt ℝ ∞ k y) (b : E) :
    fderiv ℝ k y (Complex.I • ((0:B), fderiv ℝ F y (0,b))) +
      fderiv ℝ (fderiv ℝ k) y (0,Complex.I • b) (0,F y) =
        2 * imaginaryDiv (fderiv ℝ (fderiv ℝ F) y (0,b)) := by
  have dk := ((hk.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have dF := ((h.smooth.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have dX := (hasFDerivAt_const (𝕜 := ℝ) (0:B) y).prodMk
    (h.smooth.differentiableAt (by simp)).hasFDerivAt
  have hu := dk.clm_apply dX
  have hv := (realDiv.hasFDerivAt.comp y dF).const_smul (-2 : ℝ)
  have e := DFunLike.congr_fun (hu.unique (hv.congr_of_eventuallyEq h.rate))
    ((0:B),Complex.I • b)
  change fderiv ℝ k y (0,fderiv ℝ F y (0,Complex.I • b)) +
    fderiv ℝ (fderiv ℝ k) y (0,Complex.I • b) (0,F y) =
      -2 * realDiv (fderiv ℝ (fderiv ℝ F) y (0,Complex.I • b)) at e
  rw [h.second_div, neg_mul_neg,(h.cr b).self_of_nhds] at e
  simpa only [Prod.smul_mk,smul_zero] using e

theorem bracket (hk : ContDiffAt ℝ ∞ k y) (hF : PreservesVolume k F y)
    (hG : PreservesVolume k G y) :
    determinantAction k (vbracket F G) y = -levi k y ![((0:B),F y),(0,G y)] := by
  have dF := (along_deriv (hF.smooth.differentiableAt (by simp)) hG.smooth 0).differentiableAt
  have dG := (along_deriv (hG.smooth.differentiableAt (by simp)) hF.smooth 0).differentiableAt
  have e : imaginaryDiv (fderiv ℝ (vbracket F G) y) =
      imaginaryDiv (fderiv ℝ (fderiv ℝ G) y (0,F y)) -
      imaginaryDiv (fderiv ℝ (fderiv ℝ F) y (0,G y)) := by
    change imaginaryDiv (fderiv ℝ (along 0 F G - along 0 G F) y) = _
    rw [fderiv_sub dF dG,map_sub,
      divergence_along hF.smooth hG.smooth hF.hol.self_of_nhds hG.hol.self_of_nhds,
      divergence_along hG.smooth hF.smooth hG.hol.self_of_nhds hF.hol.self_of_nhds,
      DetMetric.detD_comm,add_sub_add_left_eq_sub]
  have ht : ((0:B),vbracket F G y) =
      (0,fderiv ℝ G y (0,F y)) - (0,fderiv ℝ F y (0,G y)) := by
    simp only [vbracket,act,Pi.sub_apply,Prod.mk_sub_mk,sub_zero]
  have a := hF.rotated_rate hk (G y)
  have b := hG.rotated_rate hk (F y)
  rw [determinantAction,e,ht,smul_sub,map_sub,levi_apply hk,
    hk.isSymmSndFDerivAt (by simp) (0,G y) _,hk.isSymmSndFDerivAt (by simp) (0,F y) _]
  simp only [Prod.smul_mk,smul_zero] at a b ⊢
  linarith

end PreservesVolume
end NonlinearBKNMorphism.HarmonicMetric.VerticalDet
