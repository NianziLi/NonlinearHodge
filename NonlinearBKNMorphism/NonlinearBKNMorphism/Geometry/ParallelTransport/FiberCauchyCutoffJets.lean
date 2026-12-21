import NonlinearBKNMorphism.Geometry.ParallelTransport.FiberCauchyTranslation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith

noncomputable section

open Complex Set Filter Metric
open scoped ContDiff Topology
open NonlinearHodge.PaperGeometry.LocalDolbeault

namespace NzLean.HolomorphicConnections.FiberHomotopy

set_option maxHeartbeats 2400000

private theorem unitBarBound (f : ℂ → ℂ) (z : ℂ) : ‖dbar f z 1‖ ≤ ‖fderiv ℝ f z‖ := by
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


private theorem compactBounds {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (h : ContDiff ℝ ∞ f) {K : Set E} (hK : IsCompact K) (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, n ≤ k → ∀ z ∈ K, ‖iteratedFDeriv ℝ n f z‖ ≤ M := by
  have h' (n : ℕ) : ∃ R : ℝ, ∀ z ∈ K, ‖iteratedFDeriv ℝ n f z‖ ≤ R := by
    obtain ⟨R,hR⟩ := hK.bddAbove_image
      (h.continuous_iteratedFDeriv (m := n) (by simp)).norm.continuousOn
    exact ⟨R,fun _ hz => hR (mem_image_of_mem _ hz)⟩
  induction k with
  | zero =>
    obtain ⟨R,hR⟩ := h' 0
    refine ⟨max 1 R, le_max_left _ _,fun n hn z hz => ?_⟩
    rw [Nat.le_zero.mp hn]
    exact (hR z hz).trans (le_max_right _ _)
  | succ k ih =>
    obtain ⟨M,hm,hM⟩ := ih
    obtain ⟨R,hR⟩ := h' (k+1)
    refine ⟨max M R, hm.trans (le_max_left _ _),fun n hn z hz => ?_⟩
    rcases hn.eq_or_lt with rfl|hlt
    · exact (hR z hz).trans (le_max_right _ _)
    · exact (hM n (Nat.le_of_lt_succ hlt) z hz).trans (le_max_left _ _)

private def outerStep (x : ℝ) : ℂ := Real.smoothTransition x

private theorem outer_smooth : ContDiff ℝ ∞ outerStep :=
  ofRealCLM.contDiff.comp Real.smoothTransition.contDiff

private def radius2 (z : ℂ) : ℝ := ‖z‖ ^ 2

private theorem radius2_smooth : ContDiff ℝ ∞ radius2 :=
  contDiff_id.norm_sq ℂ

private def scaleArg (r b : ℝ) : ℂ → ℝ :=
  (b^2 - r^2)⁻¹ • ((fun _ => b^2) - radius2)

private lemma scaleArg_eq (r b : ℝ) (z : ℂ) :
    scaleArg r b z = (b^2 - ‖z‖^2) / (b^2 - r^2) := by
  rw [div_eq_mul_inv,mul_comm]
  rfl

private theorem scaleArg_smooth (r b : ℝ) : ContDiff ℝ ∞ (scaleArg r b) :=
  contDiff_const.smul (contDiff_const.sub radius2_smooth)

private def radial (r b : ℝ) : ℂ → ℂ := outerStep ∘ scaleArg r b

private theorem radial_smooth (r b : ℝ) : ContDiff ℝ ∞ (radial r b) :=
  outer_smooth.comp (scaleArg_smooth r b)

private theorem radial_le (r b : ℝ) (z : ℂ) : ‖radial r b z‖ ≤ 1 := by
  change ‖outerStep (scaleArg r b z)‖ ≤ 1
  rw [outerStep,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private theorem gap_sq {r b : ℝ} (hr : 1/2 ≤ r) (hb : r < b) :
    b - r ≤ b^2 - r^2 := by
  nlinarith only [mul_nonneg (sub_pos.mpr hb).le (show 0 ≤ b+r-1 by linarith)]

private theorem radial_one {r b : ℝ} (hr : 1/2 ≤ r) (hb : r < b)
    (z : ℂ) (hz : ‖z‖ ≤ r) : radial r b z = 1 := by
  have h := lt_of_lt_of_le (sub_pos.mpr hb) (gap_sq hr hb)
  have hu : 1 ≤ scaleArg r b z := by
    rw [scaleArg_eq,one_le_div h]
    exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg z) hz 2) _
  rw [radial,Function.comp_apply,outerStep,Real.smoothTransition.one_of_one_le hu,ofReal_one]

private theorem radial_zero {r b : ℝ} (hr : 1/2 ≤ r) (hb : r < b)
    (z : ℂ) (hz : b ≤ ‖z‖) : radial r b z = 0 := by
  have h := lt_of_lt_of_le (sub_pos.mpr hb) (gap_sq hr hb)
  have hu : scaleArg r b z ≤ 0 := by
    rw [scaleArg_eq]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (pow_le_pow_left₀ (by linarith) hz 2)) h.le
  rw [radial,Function.comp_apply,outerStep,Real.smoothTransition.zero_of_nonpos hu,ofReal_zero]

private theorem scaleArg_estimate {r b : ℝ} (hr : 1/2 ≤ r) (hb : r < b)
    {x : ℂ} {i : ℕ} (hi : 1 ≤ i) {D : ℝ}
    (hd : 1 ≤ D * (b-r)⁻¹) (hD : ‖iteratedFDeriv ℝ i radius2 x‖ ≤ D) :
    ‖iteratedFDeriv ℝ i (scaleArg r b) x‖ ≤ (D * (b-r)⁻¹)^i := by
  have h : ContDiffAt ℝ i radius2 x := (radius2_smooth.of_le (by simp)).contDiffAt
  have h' : ContDiffAt ℝ i (fun _ : ℂ => b^2) x := contDiffAt_const
  have hg := sub_pos.mpr hb
  have hs := hg.trans_le (gap_sq hr hb)
  have hs' : ContDiffAt ℝ i ((fun _ => b^2) - radius2) x := h'.sub h
  rw [scaleArg,iteratedFDeriv_const_smul_apply hs',iteratedFDeriv_sub_apply h' h,
    iteratedFDeriv_const_of_ne (Nat.ne_of_gt hi),Pi.zero_apply,zero_sub,norm_smul,norm_neg,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),mul_comm]
  have hle := (inv_le_inv₀ hs hg).mpr (gap_sq hr hb)
  have hp := pow_le_pow_right₀ hd hi
  rw [pow_one] at hp
  exact (mul_le_mul hD hle (inv_pos.mpr hs).le ((norm_nonneg _).trans hD)).trans hp


private theorem radial_bounds (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r b : ℝ), 1/2 ≤ r → r < b → b ≤ 1 →
      ∀ n : ℕ, n ≤ k → ∀ x : ℂ,
      ‖iteratedFDeriv ℝ n (radial r b) x‖ ≤ C * (b-r)⁻¹ ^ k := by
  obtain ⟨D,hd,hD⟩ := compactBounds radius2_smooth (isCompact_closedBall (0:ℂ) 1) k
  obtain ⟨M,hm,hM⟩ := compactBounds outer_smooth (isCompact_Icc (a := (0:ℝ)) (b := 1)) k
  have hk : (1:ℝ) ≤ k.factorial := by exact_mod_cast (show 1 ≤ k.factorial from Nat.factorial_pos k)
  have hK := one_le_mul_of_one_le_of_one_le hk hm
  have hC := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (n := k) hd)
  refine ⟨_,hC,fun r b hr hb h1 n hn x => ?_⟩
  have hgap := sub_pos.mpr hb
  have hi : 1 ≤ (b-r)⁻¹ := (one_le_inv₀ hgap).mpr (by linarith)
  have hR := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (n := k) hi)
  by_cases hn' : n = 0
  · subst n
    rw [norm_iteratedFDeriv_zero]
    exact (radial_le r b x).trans hR
  have hc (a : ℂ) (he : radial r b =ᶠ[𝓝 x] fun _ => a) :
      ‖iteratedFDeriv ℝ n (radial r b) x‖ ≤ (k.factorial:ℝ) * M * D ^ k * (b-r)⁻¹ ^ k := by
    rw [(he.iteratedFDeriv ℝ n).self_of_nhds,iteratedFDeriv_const_of_ne hn',Pi.zero_apply,norm_zero]
    exact zero_le_one.trans hR
  by_cases hx : ‖x‖ < r
  · apply hc 1
    have ht : ∀ᶠ z : ℂ in 𝓝 x, ‖z‖ < r :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hx
    filter_upwards [ht] with z hz using radial_one hr hb z hz.le
  by_cases hy : b < ‖x‖
  · apply hc 0
    have ht : ∀ᶠ z : ℂ in 𝓝 x, b < ‖z‖ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hy
    filter_upwards [ht] with z hz using radial_zero hr hb z hz.le
  have hxr : r ≤ ‖x‖ := le_of_not_gt hx
  have hxb : ‖x‖ ≤ b := le_of_not_gt hy
  have hX : x ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall,dist_zero_right]
    exact hxb.trans h1
  have hs := hgap.trans_le (gap_sq hr hb)
  have hm' : scaleArg r b x ∈ Icc (0:ℝ) 1 := by
    rw [scaleArg_eq,mem_Icc]
    exact ⟨div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hxb 2)) hs.le,
      (div_le_one hs).mpr (sub_le_sub_left (pow_le_pow_left₀ (by linarith) hxr 2) _)⟩
  have hu := one_le_mul_of_one_le_of_one_le hd hi
  have ht := norm_iteratedFDeriv_comp_le outer_smooth (scaleArg_smooth r b)
    (n := n) (by simp) x (fun i hii => hM i (hii.trans hn) _ hm')
    (fun i hi' hii => scaleArg_estimate hr hb hi' hu (hD i (hii.trans hn) _ hX))
  refine ht.trans ?_
  rw [mul_assoc ((k.factorial:ℝ) * M),← mul_pow]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hn)
    (zero_le_one.trans hm)) (pow_le_pow_right₀ hu hn) (zero_le_one.trans (one_le_pow₀ hu))
    (zero_le_one.trans hK)


/-- A single smooth cutoff on each pair of nested discs controls every
order of differentiation, including the first-order Dolbeault bound. -/
theorem cutoff_all_bounds_scaled : ∃ C : ℕ → ℝ, (∀ k, 1 ≤ C k) ∧
    ∀ (r b : ℝ), 1/2 ≤ r → r < b → b ≤ 1 →
    ∃ c : Cut r b (C 1 * (b-r)⁻¹), ∀ (k n : ℕ), n ≤ k → ∀ x : ℂ,
      ‖iteratedFDeriv ℝ n c.χ x‖ ≤ C k * (b-r)⁻¹ ^ k := by
  choose C hn hc using radial_bounds
  refine ⟨C,hn,fun r b hr hb h1 => ?_⟩
  have hbar (x : ℂ) : ‖bar 1 (radial r b) x‖ ≤ C 1 * (b-r)⁻¹ := by
    have h := hc 1 r b hr hb h1 1 le_rfl x
    rw [pow_one,norm_iteratedFDeriv_one] at h
    exact (unitBarBound _ _).trans h
  have hd := mul_nonneg (zero_le_one.trans (hn 1)) (inv_nonneg.mpr (sub_pos.mpr hb).le)
  exact ⟨⟨radial r b, radial_smooth r b, radial_le r b, radial_one hr hb,
    radial_zero hr hb,hbar,by linarith,hb,hd⟩, fun k => hc k r b hr hb h1⟩

theorem cutoff_all_bounds : ∃ C : ℕ → ℝ, (∀ k, 1 ≤ C k) ∧
    ∀ (r b : ℝ), 1/2 ≤ r → r < b → b ≤ 1 →
    ∃ (L : ℝ) (c : Cut r b L), ∀ (k n : ℕ), n ≤ k → ∀ x : ℂ,
      ‖iteratedFDeriv ℝ n c.χ x‖ ≤ C k * (b-r)⁻¹ ^ k := by
  obtain ⟨C, hn, hc⟩ := cutoff_all_bounds_scaled
  exact ⟨C, hn, fun r b hr hb h1 => ⟨_,hc r b hr hb h1⟩⟩

end NzLean.HolomorphicConnections.FiberHomotopy
