import Mathlib

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ComplexFiberBundle.Analysis.Elliptic.Bessel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

/-- Real Cauchy–Schwarz inequality in terms of the real-valued L² norms. -/
theorem abs_pair_le {E : Type} [MeasurableSpace E] {μ : Measure E} {f g : E → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
  have he : (∫ x, f x * g x ∂μ) = inner ℝ (hf.toLp f) (hg.toLp g) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h₁ h₂
    simp [h₁,h₂,mul_comm]
  rw [he, ← Real.norm_eq_abs]
  simpa only [Lp.norm_toLp, toReal_eLpNorm] using
    norm_inner_le_norm (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)

variable {I : Type} [Fintype I]

theorem abs_sum_le_common (F A : I → ℝ) (B : ℝ) (h : ∀ i, |F i| ≤ A i * B) :
    |∑ i, F i| ≤ (∑ i, A i) * B := by
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)

/-- Absorb finitely many small top-order terms into the left-hand norm. -/
theorem absorb_principal (R : I → ℝ) (M δ C : ℝ)
    (hsmall : (Fintype.card I : ℝ) * δ < 1)
    (h : M ≤ (∑ i, (δ * M + |R i|)) + C) :
    M ≤ ((∑ i, |R i|) + C) / (1 - (Fintype.card I : ℝ) * δ) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  apply (le_div_iff₀ (sub_pos.mpr hsmall)).mpr
  linarith

end ComplexFiberBundle.Analysis.Elliptic.Bessel
