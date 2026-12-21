import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalDivergence
import NonlinearBKNMorphism.Geometry.HarmonicMetric.DetCommutator

/-!
# Horizontal Levi form and the infinitesimal determinant action

Antisymmetrizing the differentiated divergence relation gives a scalar
operator on the curvature vector field. The commutator of its two
vertical linearizations acts trivially on the determinant.
-/

noncomputable section
namespace NonlinearBKNMorphism.HarmonicMetric.VerticalDet

open Filter Subfibrations
open scoped ContDiff Topology

variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ E]

set_option maxHeartbeats 750000

variable {H : FieldForm B E} {k : B × E → ℝ} {y : B × E}

theorem curvature_divergence
    (hd : ∀ v, ContDiffAt ℝ ∞ (H v) y)
    (hc : ∀ v, DifferentiableAt ℂ (fun z => H v (y.1,z)) y.2)
    (v w : B) :
    imaginaryDiv (fderiv ℝ (curvature H v w) y) =
      imaginaryDiv (fderiv ℝ (fderiv ℝ (H w)) y (v,H v y)) -
      imaginaryDiv (fderiv ℝ (fderiv ℝ (H v)) y (w,H w y)) := by
  have d (a b : B) :=
    (along_deriv ((hd a).differentiableAt (by simp)) (hd b) a).differentiableAt
  rw [curvature_along, fderiv_sub (d v w) (d w v), map_sub,
    divergence_along (hd v) (hd w) (hc v) (hc w),
    divergence_along (hd w) (hd v) (hc w) (hc v),
    DetMetric.detD_comm, add_sub_add_left_eq_sub]

private theorem rate_deriv (hk : ContDiffAt ℝ ∞ k y)
    {F : B × E → E} (hF : ContDiffAt ℝ ∞ F y) (v : B)
    (h : ∀ᶠ p in 𝓝 y, fderiv ℝ k p (Complex.I • (v,F p)) = 2 * imaginaryDiv (fderiv ℝ F p))
    (W : B × E) :
    fderiv ℝ k y (Complex.I • ((0:B), fderiv ℝ F y W)) +
      fderiv ℝ (fderiv ℝ k) y W (Complex.I • (v,F y)) =
        2 * imaginaryDiv (fderiv ℝ (fderiv ℝ F) y W) := by
  let J := ContinuousLinearMap.lsmul ℝ ℂ (E := B × E) Complex.I
  have dk := ((hk.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have dF := ((hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have dX := (hasFDerivAt_const (𝕜 := ℝ) v y).prodMk
    (hF.differentiableAt (by simp)).hasFDerivAt
  have hu := dk.clm_apply (J.hasFDerivAt.comp y dX)
  have hv := (imaginaryDiv.hasFDerivAt.comp y dF).const_smul (2 : ℝ)
  exact DFunLike.congr_fun (hu.unique (hv.congr_of_eventuallyEq h)) W

/-- The infinitesimal action on the Hermitian determinant in a
holomorphic frame of logarithmic squared length k. -/
def determinantAction (k : B × E → ℝ) (Z : B × E → E) (y : B × E) : ℝ :=
  fderiv ℝ k y (Complex.I • ((0:B),Z y)) - 2 * imaginaryDiv (fderiv ℝ Z y)

/-- Evaluation on two horizontal lifts. -/
theorem levi_curvature (hk : ContDiffAt ℝ ∞ k y)
    (hd : ∀ v, ContDiffAt ℝ ∞ (H v) y)
    (hc : ∀ v, DifferentiableAt ℂ (fun z => H v (y.1,z)) y.2)
    (hr : ∀ v, ∀ᶠ p in 𝓝 y, fderiv ℝ k p (Complex.I • (v,H v p)) =
        2 * imaginaryDiv (fderiv ℝ (H v) p))
    (v w : B) :
    levi k y ![(v,H v y),(w,H w y)] = determinantAction k (curvature H v w) y := by
  have e := rate_deriv hk (hd v) v (hr v) (w,H w y)
  have f := rate_deriv hk (hd w) w (hr w) (v,H v y)
  have h : ((0:B),curvature H v w y) =
      (0,fderiv ℝ (H w) y (v,H v y)) - (0,fderiv ℝ (H v) y (w,H w y)) := by
    rw [curvature_along]
    simp only [along,Pi.sub_apply,Prod.mk_sub_mk,sub_zero]
  rw [levi_apply hk,determinantAction,curvature_divergence hd hc,h,smul_sub,map_sub]
  linarith

end NonlinearBKNMorphism.HarmonicMetric.VerticalDet
