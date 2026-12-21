import NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm

/-!
# A mixed Levi form along a horizontal vector field

For a holomorphic family X(z) of tangent vectors over one fiber, it
suffices that dk(X) − i dk(iX) be holomorphic along that fiber. In the
application k is the logarithmic determinant of the relative metric.
-/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace NonlinearBKNMorphism.HarmonicMetric.VerticalDet
open Subfibrations

variable {B E : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

set_option maxHeartbeats 550000

theorem mixed_levi_zero {k : B × E → ℝ} {X : E → B × E} {q : E → ℂ} {y : B × E}
    (hk : ContDiffAt ℝ ∞ k y) (hX : DifferentiableAt ℂ X y.2)
    (hq : DifferentiableAt ℂ q y.2)
    (hr : ∀ᶠ z in 𝓝 y.2, fderiv ℝ k (y.1,z) (X z) = (q z).re)
    (hi : ∀ᶠ z in 𝓝 y.2, fderiv ℝ k (y.1,z) (Complex.I • X z) = -(q z).im)
    (a : E) : levi k y ![X y.2,(0,a)] = 0 := by
  let p : E → B × E := Prod.mk y.1
  let J := ContinuousLinearMap.lsmul ℝ ℂ (E := B × E) Complex.I
  let L := fderiv ℂ X y.2
  let d := fderiv ℝ (fderiv ℝ k) y
  let M := fderiv ℂ q y.2
  let T : E →L[ℝ] B × E := (0 : E →L[ℝ] B).prod (ContinuousLinearMap.id ℝ E)
  have dp : HasFDerivAt p T y.2 := (hasFDerivAt_const (𝕜 := ℝ) (x := y.2) y.1).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) y.2)
  have dk : HasFDerivAt (fderiv ℝ k ∘ p) (d.comp T) y.2 := by
    exact ((hk.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp
      y.2 dp
  have dh := hX.hasFDerivAt.restrictScalars ℝ
  have du := hq.hasFDerivAt.restrictScalars ℝ
  have h₁ := dk.clm_apply dh
  have h₂ := dk.clm_apply (J.hasFDerivAt.comp y.2 dh)
  have he₁ := h₁.unique ((Complex.reCLM.hasFDerivAt.comp y.2 du).congr_of_eventuallyEq hr)
  have he₂ := h₂.unique ((Complex.imCLM.hasFDerivAt.comp y.2 du).neg.congr_of_eventuallyEq hi)
  have r : d (0,Complex.I • a) (X y.2) + fderiv ℝ k y (L (Complex.I • a)) =
      (M (Complex.I • a)).re := by
    rw [add_comm]
    exact DFunLike.congr_fun he₁ (Complex.I • a)
  have t : d (0,a) (Complex.I • X y.2) + fderiv ℝ k y (Complex.I • L a) =
      -(M a).im := by
    rw [add_comm]
    exact DFunLike.congr_fun he₂ a
  rw [map_smul L,map_smul M,smul_eq_mul,Complex.mul_re,Complex.I_re,
    Complex.I_im,zero_mul,one_mul,zero_sub] at r
  rw [levi_apply hk, hk.isSymmSndFDerivAt (by simp) (X y.2) _,
    show Complex.I • ((0:B),a) = (0,Complex.I • a) by simp,sub_eq_zero]
  exact add_right_cancel (t.trans r.symm)

end NonlinearBKNMorphism.HarmonicMetric.VerticalDet
