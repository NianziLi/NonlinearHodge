import NonlinearBKNMorphism.Analysis.ComplexAnalysis.CauchyGreenPrimitive
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

noncomputable section

open Complex Set Filter
open scoped ContDiff Topology
open NonlinearHodge.PaperGeometry.LocalDolbeault

namespace NzLean.HolomorphicConnections.FiberHomotopy

private def stepC (x : ℝ) : ℂ := Real.smoothTransition x

private theorem stepC_smooth : ContDiff ℝ ∞ stepC :=
  ofRealCLM.contDiff.comp Real.smoothTransition.contDiff

private theorem stepC_zero (x : ℝ) (hx : x ≤ 0) : stepC x = 0 := by
  rw [stepC, Real.smoothTransition.zero_of_nonpos hx, ofReal_zero]

private theorem stepC_one (x : ℝ) (hx : 1 ≤ x) : stepC x = 1 := by
  rw [stepC, Real.smoothTransition.one_of_one_le hx, ofReal_one]

private theorem stepC_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ stepC x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image
    (stepC_smooth.continuous_fderiv (by simp)).norm.continuousOn
  have hn : 0 ≤ C := (norm_nonneg _).trans
    (hC (mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)))
  refine ⟨C, hn, fun x => ?_⟩
  by_cases hx : x < 0
  · have e : stepC =ᶠ[𝓝 x] fun _ => (0:ℂ) := by
      filter_upwards [gt_mem_nhds hx] with y hy using stepC_zero y (le_of_lt hy)
    rw [e.fderiv_eq]
    simpa using hn
  by_cases hy : 1 < x
  · have e : stepC =ᶠ[𝓝 x] fun _ => (1:ℂ) := by
      filter_upwards [lt_mem_nhds hy] with y hy' using stepC_one y (le_of_lt hy')
    rw [e.fderiv_eq]
    simpa using hn
  exact hC (mem_image_of_mem _ (show x ∈ Icc (0:ℝ) 1 from ⟨le_of_not_gt hx, le_of_not_gt hy⟩))

private theorem bar_le (f : ℂ → ℂ) (z : ℂ) : ‖dbar f z 1‖ ≤ ‖fderiv ℝ f z‖ := by
  let L := fderiv ℝ f z
  have h₁ := L.le_opNorm 1
  have h₂ := L.le_opNorm I
  rw [norm_one,mul_one] at h₁
  rw [norm_I,mul_one] at h₂
  have h₃ := norm_add_le (L 1) (I • L I)
  rw [norm_smul, norm_I, one_mul] at h₃
  change ‖antiPart L 1‖ ≤ ‖L‖
  rw [antiPart_apply, smul_eq_mul I (1:ℂ), mul_one, norm_smul, norm_inv, Complex.norm_two]
  linarith only [h₁,h₂,h₃]

/-- Smooth radial cutoffs with a common bound on the scaled Dolbeault derivative. -/
theorem cutoff_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (r b : ℝ), 0 < r → r < b →
    ∃ χ : ℂ → ℂ, ContDiff ℝ ∞ χ ∧ (∀ z, ‖χ z‖ ≤ 1) ∧
      (∀ z, ‖z‖ ≤ r → χ z = 1) ∧ (∀ z, b ≤ ‖z‖ → χ z = 0) ∧
      (∀ z, ‖dbar χ z 1‖ ≤ C / (b-r)) := by
  obtain ⟨C,hn,hC⟩ := stepC_bound
  refine ⟨C,hn,fun r b hr hrb => ?_⟩
  have hb := sub_pos.mpr hrb
  let g : ℂ → ℝ := fun z => (b - ‖z‖) / (b-r)
  let χ := stepC ∘ g
  have h1 (z : ℂ) (hz : ‖z‖ ≤ r) : χ z = 1 :=
    stepC_one _ ((one_le_div hb).mpr (sub_le_sub_left hz _))
  have h0 : χ =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : ℂ) := by
    have he : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < r :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using hr)
    filter_upwards [he] with z hz using h1 z hz.le
  have hs (z : ℂ) (hz : z ≠ 0) : ContDiffAt ℝ ∞ g z :=
    (contDiffAt_const.sub (contDiffAt_id.norm ℂ hz)).div_const _
  refine ⟨χ,contDiff_iff_contDiffAt.mpr (fun z => ?_),fun z => ?_,h1,fun z hz => ?_,fun z => ?_⟩
  · by_cases hz : z = 0
    · subst z
      exact contDiffAt_const.congr_of_eventuallyEq h0
    exact stepC_smooth.contDiffAt.comp z (hs z hz)
  · change ‖stepC (g z)‖ ≤ 1
    rw [stepC,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · exact stepC_zero _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) hb.le)
  · refine (bar_le χ z).trans ?_
    by_cases hz : z = 0
    · subst z
      rw [h0.fderiv_eq]
      simpa using div_nonneg hn hb.le
    have hl : LipschitzWith ⟨(b-r)⁻¹,inv_nonneg.mpr hb.le⟩ g := by
      apply LipschitzWith.of_dist_le_mul
      intro v w
      change dist ((b - ‖v‖) / (b-r)) ((b - ‖w‖) / (b-r)) ≤ (b-r)⁻¹ * dist v w
      rw [Real.dist_eq, ← sub_div, sub_sub_sub_cancel_left, abs_div, abs_of_pos hb,
        div_eq_mul_inv, mul_comm, dist_comm, dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le w v) (inv_nonneg.mpr hb.le)
    change ‖fderiv ℝ (stepC ∘ g) z‖ ≤ _
    rw [fderiv_comp z (stepC_smooth.differentiable (by simp) _) ((hs z hz).differentiableAt (by simp)),
      div_eq_mul_inv]
    exact ((fderiv ℝ stepC (g z)).opNorm_comp_le _).trans
      (mul_le_mul (hC _) (norm_fderiv_le_of_lipschitz ℝ hl) (norm_nonneg _) hn)

end NzLean.HolomorphicConnections.FiberHomotopy
