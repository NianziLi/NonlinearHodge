import NonlinearBKNMorphism.Analysis.ComplexAnalysis.CauchyGreenPrimitive
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-!
# Interior first derivative estimates in the complex plane

The circular mean of the complex gradient has derivative controlled by
the Laplacian. A second circular mean, of (w − z)u(w), recovers this
gradient at the center from the values and the Laplacian alone.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

open Filter Set Complex InnerProductSpace Laplacian MeasureTheory Metric
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyGreen
open scoped ComplexConjugate ContDiff Interval Topology

namespace Planar

def grad (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ u z 1 : ℂ) - (fderiv ℝ u z I : ℂ) * I

def moment (u : ℂ → ℝ) (z w : ℂ) : ℂ := (w-z) * (u w : ℂ)


theorem grad_smooth {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (grad u) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  exact (Complex.ofRealCLM.contDiff.comp (hd.clm_apply contDiff_const)).sub
    ((Complex.ofRealCLM.contDiff.comp (hd.clm_apply contDiff_const)).mul contDiff_const)

theorem moment_smooth {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (z : ℂ) :
    ContDiff ℝ ∞ (moment u z) :=
  (contDiff_id.sub contDiff_const).mul (Complex.ofRealCLM.contDiff.comp hu)

theorem dbar_grad {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (z : ℂ) :
    2 * LocalDolbeault.dbar (grad u) z 1 = (Δ u z : ℂ) := by
  let h := fderiv ℝ (fderiv ℝ u) z
  have hd := (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have he (w : ℂ) :
      HasFDerivAt (fun y : ℂ => (fderiv ℝ u y w : ℂ))
        (Complex.ofRealCLM.comp (h.flip w)) z := by
    have hv : HasFDerivAt (fun y => fderiv ℝ u y w) (h.flip w) z := by
      have ht := (hd z).hasFDerivAt.clm_apply (hasFDerivAt_const w z)
      simpa using ht
    exact Complex.ofRealCLM.hasFDerivAt.comp z hv
  have hf (w : ℂ) :
      fderiv ℝ (grad u) z w = (h w 1 : ℂ) - (h w I : ℂ) * I := by
    rw [mul_comm _ I]
    exact DFunLike.congr_fun ((he 1).sub ((he I).mul_const I)).fderiv w
  have hs : h 1 I = h I 1 :=
    hu.contDiffAt.isSymmSndFDerivAt (by simp) 1 I
  rw [LocalDolbeault.dbar, LocalDolbeault.antiPart_apply]
  change 2 * ((2 : ℂ)⁻¹ * (fderiv ℝ (grad u) z 1 +
    I * fderiv ℝ (grad u) z (I*1))) = _
  rw [mul_one,hf,hf,hs,laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,ofReal_add]
  change 2 * (2⁻¹ * ((h 1 1 : ℂ) - (h I 1 : ℂ) * I +
    I * ((h I 1 : ℂ) - (h I I : ℂ) * I))) = (h 1 1 : ℂ) + (h I I : ℂ)
  linear_combination -(h I I : ℂ) * Complex.I_sq


theorem dbar_affine {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (x z : ℂ) :
    2 * LocalDolbeault.dbar (fun w => (w-x) * g w) z 1 =
    (z-x) * (2 * LocalDolbeault.dbar g z 1) := by
  have h (v : ℂ) :
      fderiv ℝ (fun w => (w-x) * g w) z v = (z-x)*fderiv ℝ g z v + g z*v := by
    exact DFunLike.congr_fun (((hasFDerivAt_id _).sub_const x).mul
      (hg.differentiable (by simp) z).hasFDerivAt).fderiv v
  simp only [LocalDolbeault.dbar, LocalDolbeault.antiPart_apply,smul_eq_mul,mul_one,h]
  linear_combination g z * Complex.I_sq

theorem dbar_real {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (z : ℂ) :
    2 * LocalDolbeault.dbar (fun w => (u w : ℂ)) z 1 = conj (grad u z) := by
  have hc : HasFDerivAt (fun w => (u w : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ u z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z ((hu.differentiable (by simp) z).hasFDerivAt)
  rw [LocalDolbeault.dbar,LocalDolbeault.antiPart_apply]
  change 2 * ((2 : ℂ)⁻¹ * (fderiv ℝ (fun w => (u w : ℂ)) z 1 +
    I * fderiv ℝ (fun w => (u w : ℂ)) z (I*1))) = _
  simp only [mul_one,hc.fderiv,ContinuousLinearMap.comp_apply,ofRealCLM_apply,
    grad,map_sub,map_mul,conj_ofReal,conj_I]
  ring

theorem dbar_moment {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (x z : ℂ) :
    2 * LocalDolbeault.dbar (moment u x) z 1 = (z-x) * conj (grad u z) := by
  exact (dbar_affine (Complex.ofRealCLM.contDiff.comp hu) x z).trans
    (congrArg ((z-x) * ·) (dbar_real hu z))


def dir (θ : ℝ) : ℂ := Complex.exp (θ * I)

theorem norm_dir (θ : ℝ) : ‖dir θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem dir_mul_conj (θ : ℝ) : dir θ * conj (dir θ) = 1 := by
  rw [Complex.mul_conj, ← Complex.sq_norm, norm_dir]
  simp

theorem mean_continuous {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (x : ℂ) :
    Continuous (circularMean g x) := by
  have h : ContDiff ℝ ∞ (fun q : ℝ × ℝ => g (circleMap x q.1 q.2)) := by
    refine hg.comp (f := fun q : ℝ × ℝ => circleMap x q.1 q.2) ?_
    unfold circleMap
    change ContDiff ℝ ∞ (fun q : ℝ × ℝ => x + Complex.ofRealCLM q.1 * Complex.exp (Complex.ofRealCLM q.2 * I))
    fun_prop
  exact (contDiff_parameterIntervalIntegral _ h 0 (2 * Real.pi)).continuous

theorem mean_zero (g : ℂ → ℂ) (x : ℂ) :
    circularMean g x 0 = ((2 * Real.pi : ℝ) : ℂ) * g x := by
  simp [circularMean, circleMap]

theorem mean_derivative {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (x : ℂ)
    {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (circularMean g x)
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        conj (dir θ) * (2 * LocalDolbeault.dbar g (circleMap x r θ) 1)) r := by
  refine (circularMean_derivative_dbar g hg x r hr).congr_deriv ?_
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  let z := circleMap x r θ
  have eq : LocalDolbeault.dbar g z (dir θ) =
      conj (dir θ) * LocalDolbeault.dbar g z 1 := by
    simpa [LocalDolbeault.dbar, smul_eq_mul] using
      (LocalDolbeault.antiPart_smul (fderiv ℝ g z) (dir θ) (1 : ℂ))
  change 2 * LocalDolbeault.dbar g z (dir θ) =
    conj (dir θ) * (2 * LocalDolbeault.dbar g z 1)
  rw [eq]
  ring

theorem mean_norm {g : ℝ → ℂ} {M : ℝ} (h : ∀ θ, ‖g θ‖ ≤ M) :
    ‖∫ θ in (0 : ℝ)..(2 * Real.pi), g θ‖ ≤ M * (2 * Real.pi) := by
  simpa only [sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := 2 * Real.pi) (f := g) (fun θ _ => h θ))

theorem estimate_zero {f : ℝ → ℂ} (hf : Continuous f) {r M : ℝ} (hr : 0 ≤ r)
    (h : ∀ t ∈ Ioc 0 r, ∃ d, HasDerivAt f d t ∧ ‖d‖ ≤ M) :
    ‖f r - f 0‖ ≤ M * r := by
  let g : ℝ → ℂ := fun t => f (r-t)
  have hd (t : ℝ) (ht : t ∈ Ico 0 r) :
      HasDerivAt g (deriv g t) t ∧ ‖deriv g t‖ ≤ M := by
    obtain ⟨d, h₁, h₂⟩ := h (r-t) ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
    have hg : HasDerivAt g (-d) t := by
      simpa [g, Function.comp_def] using h₁.scomp t ((hasDerivAt_id' t).const_sub r)
    rw [hg.deriv]
    exact ⟨hg,by simpa using h₂⟩
  have he := norm_image_sub_le_of_norm_deriv_right_le_segment
    (show ContinuousOn g (Icc 0 r) from (hf.comp (continuous_const.sub continuous_id)).continuousOn)
    (fun t ht => (hd t ht).1.hasDerivWithinAt)
    (fun t ht => (hd t ht).2) r ⟨hr,le_rfl⟩
  rw [norm_sub_rev]
  simpa [g] using he


theorem circle_mem (x : ℂ) {R r : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) (θ : ℝ) :
    circleMap x r θ ∈ closedBall x R :=
  Metric.mem_closedBall.mpr ((circleMap_mem_sphere x hr θ : dist _ x = r).le.trans hR)

theorem mean_grad_error {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) {x : ℂ}
    {R M : ℝ} (hR : 0 ≤ R) (hb : ∀ z ∈ closedBall x R, |Δ u z| ≤ M) :
    ‖circularMean (grad u) x R - circularMean (grad u) x 0‖ ≤ M * (2 * Real.pi) * R := by
  refine estimate_zero (mean_continuous (grad_smooth hu) x) hR ?_
  intro r hr
  refine ⟨_,mean_derivative (grad_smooth hu) x hr.1.ne', mean_norm ?_⟩
  intro θ
  rw [dbar_grad hu, norm_mul,norm_conj,norm_dir,one_mul,norm_real,Real.norm_eq_abs]
  exact hb _ (circle_mem x hr.1.le hr.2 θ)

theorem mean_conj (g : ℂ → ℂ) (x : ℂ) (r : ℝ) :
    conj (circularMean g x r) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), conj (g (circleMap x r θ)) :=
  (Complex.conjLIE.toLinearIsometry.intervalIntegral_comp_comm
    (fun θ => g (circleMap x r θ))).symm

theorem mean_moment_derivative {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (x : ℂ)
    {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (circularMean (moment u x) x) ((r : ℂ) * conj (circularMean (grad u) x r)) r := by
  refine (mean_derivative (moment_smooth hu x) x hr).congr_deriv ?_
  rw [mean_conj, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [dbar_moment hu, circleMap_sub_center, circleMap_zero]
  change conj (dir θ) * ((r * dir θ) * _) = _
  linear_combination r * conj (grad u (circleMap x r θ)) * dir_mul_conj θ

theorem mean_moment_error {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) {x : ℂ}
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hb : ∀ z ∈ closedBall x R, |Δ u z| ≤ M) :
    ‖circularMean (moment u x) x R -
      (R : ℂ)^2 / 2 * conj (circularMean (grad u) x 0)‖ ≤
      (R * (M * (2 * Real.pi) * R)) * R := by
  let m := circularMean (grad u) x
  let H := circularMean (moment u x) x
  let e (t : ℝ) := H t - (t : ℂ)^2 / 2 * conj (m 0)
  have hc : Continuous e :=
    (mean_continuous (moment_smooth hu x) x).sub (by fun_prop)
  have he : e 0 = 0 := by simp [e,H,mean_zero,moment]
  change ‖e R‖ ≤ _
  rw [← sub_zero (e R), ← he]
  refine estimate_zero hc hR ?_
  intro t ht
  refine ⟨(t : ℂ) * conj (m t - m 0), ?_, ?_⟩
  · have h : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    refine ((mean_moment_derivative hu x ht.1.ne').sub
      (((h.pow 2).div_const 2).mul_const (conj (m 0)))).congr_deriv ?_
    simp [m]
    ring
  · rw [norm_mul,norm_conj,norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
    exact mul_le_mul ht.2 ((mean_grad_error hu ht.1.le
      (fun z hz => hb z (closedBall_subset_closedBall ht.2 hz))).trans
      (mul_le_mul_of_nonneg_left ht.2 (by positivity))) (norm_nonneg _) hR


theorem grad_bound {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) {x : ℂ}
    {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hb : ∀ z ∈ closedBall x R, |u z| ≤ M ∧ |Δ u z| ≤ M) :
    ‖grad u x‖ ≤ (2/R + 2*R)*M := by
  have hm : ‖circularMean (moment u x) x R‖ ≤ R * M * (2 * Real.pi) := by
    apply mean_norm
    intro θ
    rw [moment,norm_mul,circleMap_sub_center,norm_circleMap_zero,abs_of_pos hR,
      norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb _ (circle_mem x hR.le le_rfl θ)).1 hR.le
  have he := mean_moment_error hu hR.le hM (x := x) (fun z hz => (hb z hz).2)
  rw [norm_sub_rev] at he
  have hnorm {a b : ℂ} {s t : ℝ} (ha : ‖a - b‖ ≤ s) (hb : ‖b‖ ≤ t) : ‖a‖ ≤ s + t := by
    simpa using (norm_add_le (a-b) b).trans (add_le_add ha hb)
  have hh := hnorm he hm
  rw [norm_mul,norm_div,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos hR,norm_ofNat,
    norm_conj,mean_zero,norm_mul,norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hh
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < R ^ 2 / 2 * (2 * Real.pi))).mp
  rw [mul_assoc (R ^ 2 / 2)]
  refine hh.trans ?_
  field_simp
  exact le_of_eq (by ring)

theorem norm_fderiv_le (u : ℂ → ℝ) (x : ℂ) : ‖fderiv ℝ u x‖ ≤ 2 * ‖grad u x‖ := by
  have h₁ : ‖fderiv ℝ u x 1‖ ≤ ‖grad u x‖ := by
    simpa [grad] using Complex.abs_re_le_norm (grad u x)
  have h₂ : ‖fderiv ℝ u x I‖ ≤ ‖grad u x‖ := by
    simpa [grad] using Complex.abs_im_le_norm (grad u x)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have hz : z.re • (1 : ℂ) + z.im • I = z := by simp [Complex.real_smul]
  calc
    ‖fderiv ℝ u x z‖ = ‖z.re • fderiv ℝ u x 1 + z.im • fderiv ℝ u x I‖ := by
      rw [← map_smul, ← map_smul, ← map_add, hz]
    _ ≤ _ := (norm_add_le _ _).trans (by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      have hb := add_le_add
        (mul_le_mul (Complex.abs_re_le_norm z) h₁ (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (Complex.abs_im_le_norm z) h₂ (norm_nonneg _) (norm_nonneg _))
      exact hb.trans (le_of_eq (by ring)))


/-- Smooth extension agreeing on a neighborhood of the prescribed closed disk. -/
theorem extend {u : ℂ → ℝ} {x : ℂ} {R T : ℝ} (hR : 0 < R) (hT : R < T)
    (hu : ∀ z ∈ ball x T, ContDiffAt ℝ ∞ u z) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ ∀ z ∈ closedBall x R, g =ᶠ[𝓝 z] u := by
  let c : ContDiffBump x := ⟨(2*R+T)/3,(R+2*T)/3,by linarith,by linarith⟩
  let g (z : ℂ) := c z * u z
  refine ⟨g,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro z
    by_cases hz : z ∈ closedBall x c.rOut
    · exact c.contDiff.contDiffAt.mul (hu z (closedBall_subset_ball
        (show c.rOut < T from by change (R+2*T)/3 < T; linarith) hz))
    · have eq : g =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
        have h : c y = 0 := c.zero_of_le_dist
          (le_of_not_ge (fun hle => hy (mem_closedBall.mpr hle)))
        simp [g, h]
      exact contDiffAt_const.congr_of_eventuallyEq eq
  · intro z hz
    have hz' : z ∈ ball x c.rIn := closedBall_subset_ball
      (show R < c.rIn from by change R < (2*R+T)/3; linarith) hz
    filter_upwards [isOpen_ball.mem_nhds hz'] with y hy
    simp [g, c.one_of_mem_closedBall (ball_subset_closedBall hy)]

end Planar

open Planar

/-- Interior estimate for a scalar function and its Euclidean Laplacian.
The constant is deliberately coarse so that only the open disk is needed. -/
theorem gradient_estimate {u : ℂ → ℝ} {x : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hu : ∀ z ∈ ball x R, ContDiffAt ℝ ∞ u z)
    (hb : ∀ z ∈ ball x R, |u z| ≤ M ∧ |Δ u z| ≤ M) :
    ‖fderiv ℝ u x‖ ≤ (8/R + 2*R)*M := by
  obtain ⟨g,hg,he⟩ := Planar.extend (half_pos hR) (half_lt_self hR) hu
  have hd (z : ℂ) (hz : z ∈ closedBall x (R/2)) : |g z| ≤ M ∧ |Δ g z| ≤ M := by
    rw [(he z hz).eq_of_nhds,(laplacian_congr_nhds (he z hz)).eq_of_nhds]
    exact hb z (closedBall_subset_ball (half_lt_self hR) hz)
  rw [← (he x (mem_closedBall_self (half_pos hR).le)).fderiv_eq]
  refine (norm_fderiv_le g x).trans
    ((mul_le_mul_of_nonneg_left (grad_bound hg (half_pos hR) hM hd) (by norm_num : 0 ≤ (2:ℝ))).trans ?_)
  exact le_of_eq (by field_simp; ring)


namespace Planar

def flux (u : ℂ → ℝ) (x w : ℂ) : ℂ := (w-x) * grad u w

theorem flux_smooth {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (x : ℂ) :
    ContDiff ℝ ∞ (flux u x) :=
  (contDiff_id.sub contDiff_const).mul (grad_smooth hu)

theorem flux_bound {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) {x : ℂ}
    {R M : ℝ} (hR : 0 ≤ R) (hb : ∀ z ∈ closedBall x R, |Δ u z| ≤ M) :
    ‖circularMean (flux u x) x R‖ ≤ R * M * (2 * Real.pi) * R := by
  have hz : circularMean (flux u x) x 0 = 0 := by simp [mean_zero,flux]
  rw [← sub_zero (circularMean (flux u x) x R), ← hz]
  refine estimate_zero (mean_continuous (flux_smooth hu x) x) hR ?_
  intro r hr
  refine ⟨_, mean_derivative (flux_smooth hu x) x hr.1.ne', mean_norm ?_⟩
  intro θ
  unfold flux
  rw [dbar_affine (grad_smooth hu), dbar_grad hu, norm_mul,norm_conj,norm_dir,one_mul,
    norm_mul,circleMap_sub_center,norm_circleMap_zero,abs_of_pos hr.1,
    norm_real,Real.norm_eq_abs]
  exact mul_le_mul hr.2 (hb _ (circle_mem x hr.1.le hr.2 θ)) (abs_nonneg _) hR

theorem mean_real_derivative {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (x : ℂ)
    {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (circularMean (fun w => (u w : ℂ)) x)
      ((r : ℂ)⁻¹ * conj (circularMean (flux u x) x r)) r := by
  have hc : ContDiff ℝ ∞ (fun w => (u w : ℂ)) := Complex.ofRealCLM.contDiff.comp hu
  refine (mean_derivative hc x hr).congr_deriv ?_
  rw [mean_conj, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [dbar_real hu, flux,circleMap_sub_center,circleMap_zero,map_mul,map_mul,conj_ofReal]
  unfold dir
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  field_simp


theorem mean_real_error {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) {x : ℂ}
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hb : ∀ z ∈ closedBall x R, |Δ u z| ≤ M) :
    |(∫ θ in (0:ℝ)..2 * Real.pi, u (circleMap x R θ)) - (2 * Real.pi) * u x| ≤
      (2 * Real.pi) * R^2 * M := by
  have hc : ContDiff ℝ ∞ (fun w => (u w : ℂ)) := Complex.ofRealCLM.contDiff.comp hu
  have he : ‖circularMean (fun w => (u w : ℂ)) x R -
      circularMean (fun w => (u w : ℂ)) x 0‖ ≤ M * (2 * Real.pi) * R * R := by
    refine estimate_zero (mean_continuous hc x) hR ?_
    intro t ht
    refine ⟨_, mean_real_derivative hu x ht.1.ne', ?_⟩
    rw [norm_mul,norm_inv,norm_real,Real.norm_eq_abs,abs_of_pos ht.1,norm_conj,
      inv_mul_le_iff₀ ht.1]
    refine (flux_bound hu ht.1.le (x := x)
      (fun z hz => hb z (closedBall_subset_closedBall ht.2 hz))).trans ?_
    rw [mul_assoc t M, mul_assoc t]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht.2
      (by positivity)) ht.1.le
  rw [mean_zero,circularMean,intervalIntegral.integral_ofReal,← ofReal_mul,← ofReal_sub,
    norm_real,Real.norm_eq_abs] at he
  exact he.trans (le_of_eq (by ring))

end Planar

/-- Error in the unnormalized circular mean of a real function. -/
theorem circle_error {u : ℂ → ℝ} {x : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hopen : ∃ R' > R, ∀ z ∈ Metric.ball x R', ContDiffAt ℝ ∞ u z)
    (hb : ∀ z ∈ Metric.closedBall x R, |Δ u z| ≤ M) :
    |(∫ θ in (0:ℝ)..2 * Real.pi, u (circleMap x R θ)) - (2 * Real.pi) * u x| ≤
      (2 * Real.pi) * R^2 * M := by
  obtain ⟨T,hT,hu⟩ := hopen
  obtain ⟨g,hg,he⟩ := Planar.extend hR hT hu
  have hd (z : ℂ) (hz : z ∈ closedBall x R) : |Δ g z| ≤ M := by
    rw [(laplacian_congr_nhds (he z hz)).eq_of_nhds]
    exact hb z hz
  have ht : (fun θ => g (circleMap x R θ)) = (fun θ => u (circleMap x R θ)) :=
    funext fun θ => (he _ (circle_mem x hR.le le_rfl θ)).eq_of_nhds
  have hl := mean_real_error hg hR.le hM hd
  rw [ht,(he x (mem_closedBall_self hR.le)).eq_of_nhds] at hl
  exact hl

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

