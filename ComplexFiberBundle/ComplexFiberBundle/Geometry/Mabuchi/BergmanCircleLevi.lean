import ComplexFiberBundle.Geometry.Mabuchi.BergmanPlaneJet
import ComplexFiberBundle.Geometry.Mabuchi.RoofAlex
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.CircleAverage

noncomputable section
open Filter Set Topology Metric ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
open scoped ContDiff
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman
set_option maxHeartbeats 2400000

open Complex (I)

private theorem quarter_turn_average (f : ℂ → ℝ) (r : ℝ) :
    Real.circleAverage (fun z => f (I*z)) 0 r = Real.circleAverage f 0 r := by
  have he (θ : ℝ) : I * circleMap 0 r θ = circleMap 0 r (θ + Real.pi/2) := by
    simp only [circleMap,zero_add,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_ofNat,
      add_mul,Complex.exp_add,Complex.exp_pi_div_two_mul_I]
    ring
  rw [Real.circleAverage_def,Real.circleAverage_eq_integral_add (Real.pi/2)]
  simp_rw [he]

private theorem half_turn_average (f : ℂ → ℝ) (r : ℝ) :
    Real.circleAverage (fun z => f (-z)) 0 r = Real.circleAverage f 0 r := by
  rw [← Real.circleAverage_neg_radius (f := f) (R := r)]
  simp [Real.circleAverage_def,circleMap]

/-- Orthogonal increments separate out the trace of a real bilinear form. -/
theorem plane_quarter_trace (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (z : ℂ) :
    B z z + B (I*z) (I*z) = (B 1 1 + B I I) * ‖z‖^2 := by
  have ha : z = z.re • (1 : ℂ) + z.im • I := by
    simpa only [Complex.real_smul,mul_one] using (Complex.re_add_im z).symm
  have hb : I*z = z.re • I - z.im • (1 : ℂ) := by
    conv_lhs => rw [ha]
    simp only [Complex.real_smul,mul_one,mul_add]
    linear_combination (z.im : ℂ) * Complex.I_mul_I
  rw [hb,Complex.sq_norm,Complex.normSq_apply]
  conv_lhs => lhs; rw [ha]
  simp only [map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul]
  ring

private theorem plane_central_upper {f : ℂ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      f z + f (-z) ≤ 2*f 0 + fderiv ℝ (fderiv ℝ f) 0 z z + 2*δ*‖z‖^2 := by
  let D := {z : ℂ | DifferentiableAt ℝ f z}
  have hd : DifferentiableOn ℝ f D := fun z hz =>
    (show DifferentiableAt ℝ f z from hz).differentiableWithinAt
  have ht := alex_taylor (D := D) (Plane.near hf) hd
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have hu : ∀ᶠ z in 𝓝 (0 : ℂ),
      f z - (f 0 + fderiv ℝ f 0 z + 1/2 * fderiv ℝ (fderiv ℝ f) 0 z z) ≤ δ*‖z‖^2 := by
    filter_upwards [ht.def hδ] with z hz
    have hh : contactPoly f 0 0 z =
        f 0 + fderiv ℝ f 0 z + 1/2 * fderiv ℝ (fderiv ℝ f) 0 z z := by
      change f 0 + fderiv ℝ f 0 (z-0) + 1/2 *
        (fderiv ℝ (fderiv ℝ f) 0 + (0:ℝ) • alexForm ℂ) (z-0) (z-0) = _
      simp
    simp only [Real.norm_eq_abs,sub_zero,abs_of_nonneg (sq_nonneg ‖z‖),hh] at hz
    exact (le_abs_self _).trans hz
  have hn : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.tendsto (0 : ℂ))
  filter_upwards [hu,hn.eventually hu] with z h₁ h₂
  simp only [map_neg,neg_apply,neg_neg,norm_neg] at h₂
  linarith

/-- The local submean inequality forces nonnegative parameter Levi form. -/
theorem levi_of_circle {f : ℂ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), f 0 ≤ Real.circleAverage f 0 r) : 0 ≤ leviT f 0 := by
  by_contra! hneg
  let δ := -leviT f 0 / 2
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨R,hR,ht⟩ := Metric.eventually_nhds_iff.mp
    ((plane_central_upper hf hδ).and (Plane.near hf))
  obtain ⟨r,hr,hsmall,hr'⟩ := (h.and
    (((eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin))).exists
  let g := fun z => f z + f (-z)
  have hnorm (z : ℂ) (hz : z ∈ sphere (0:ℂ) |r|) : ‖z‖ = r := by
    simpa only [mem_sphere,dist_zero_right,abs_of_pos hr'] using hz
  have hs (z : ℂ) (hz : ‖z‖ = r) := ht (y := z) (by rwa [dist_zero_right,hz])
  have hc (z : ℂ) (hz : ‖z‖ = r) : ContinuousAt f z := (hs z hz).2.continuousAt
  have hn (z : ℂ) (hz : ‖z‖ = r) : ContinuousAt (fun w => f (-w)) z :=
    (hc (-z) (by rwa [norm_neg])).comp continuousAt_id.neg
  have hg (z : ℂ) (hz : ‖z‖ = r) : ContinuousAt g z := (hc z hz).add (hn z hz)
  have hi : CircleIntegrable f 0 r :=
    ContinuousOn.circleIntegrable' fun z hz => (hc z (hnorm z hz)).continuousWithinAt
  have hj : CircleIntegrable (fun w => f (-w)) 0 r :=
    ContinuousOn.circleIntegrable' fun z hz => (hn z (hnorm z hz)).continuousWithinAt
  have hk : CircleIntegrable (fun w => g (I*w)) 0 r := by
    apply ContinuousOn.circleIntegrable'
    intro z hz
    exact ((hg (I*z) (by rw [norm_mul,Complex.norm_I,one_mul,hnorm z hz])).comp
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hav : Real.circleAverage (fun z => g z + g (I*z)) 0 r =
      4 * Real.circleAverage f 0 r := by
    rw [Real.circleAverage_fun_add (show CircleIntegrable g 0 r from hi.fun_add hj) hk,
      quarter_turn_average]
    unfold g
    rw [Real.circleAverage_fun_add hi hj,half_turn_average]
    ring
  have hu : Real.circleAverage (fun z => g z + g (I*z)) 0 r ≤
      4 * f 0 + 2 * leviT f 0 * r^2 := by
    apply Real.circleAverage_mono_on_of_le_circle ((hi.fun_add hj).fun_add hk)
    intro z hz
    have hz₁ := hnorm z hz
    have hz₂ : ‖I*z‖ = r := by rw [norm_mul,Complex.norm_I,one_mul,hz₁]
    have hu₁ := (hs z hz₁).1
    have hu₂ := (hs (I*z) hz₂).1
    have htr := plane_quarter_trace (fderiv ℝ (fderiv ℝ f) 0) z
    rw [hz₁] at htr hu₁
    rw [hz₂] at hu₂
    unfold δ leviT at hu₁ hu₂
    unfold g leviT
    linarith only [hu₁,hu₂,htr]
  rw [hav] at hu
  linarith only [hu,hr,mul_neg_of_neg_of_pos hneg (sq_pos_of_pos hr')]

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
