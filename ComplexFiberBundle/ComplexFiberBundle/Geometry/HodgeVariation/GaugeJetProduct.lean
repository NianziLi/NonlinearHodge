import ComplexFiberBundle.Geometry.HodgeVariation.GaugeSobolevInverse
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeJetSup

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet.JetBound

variable {U : Set ℂ} {i j k : ℕ} {f g : ℕ → ℂ → ℂ}

private theorem product_order_zero (hf : JetBound U i f) (hg : JetBound U j g)
    (hU : IsOpen U) (hi : 2 ≤ i) :
    JetBound U 0 (fun n z => f n z * g n z) := by
  apply of_order_zero (fun n z hz => (hf.1 n z hz).mul (hg.1 n z hz))
  intro K hK hs
  obtain ⟨M,hM⟩ := sup_bound hf hU [] hi K hK hs
  obtain ⟨B,hB⟩ := hg.order_zero K hK hs
  refine ⟨‖M‖ * B,fun n => ?_⟩
  have hc : ContinuousOn (fun z => f n z * g n z) K :=
    fun z hz => ((hf.1 n z (hs hz)).mul (hg.1 n z (hs hz))).continuousAt.continuousWithinAt
  calc
    _ ≤ lpNorm (M • g n) 2 (volume.restrict K) := by
      rw [← toReal_eLpNorm,← toReal_eLpNorm]
      apply ENNReal.toReal_mono ((hg.compact hK hs n).const_smul M).eLpNorm_ne_top
      apply eLpNorm_mono_ae (hc.aestronglyMeasurable hK.measurableSet)
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,norm_mul]
      exact mul_le_mul_of_nonneg_right ((hM n z hz).trans (le_abs_self M)) (norm_nonneg _)
    _ ≤ _ := by rw [lpNorm_const_smul]; exact mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _)

/-- The Leibniz rule spends one derivative on exactly one factor. The
remaining total order guarantees a locally uniformly bounded factor when
the induction reaches order zero. -/
theorem mul_jet_le (hf : JetBound U i f) (hg : JetBound U j g)
    (hU : IsOpen U) (h₁ : k ≤ i) (h₂ : k ≤ j) (hs : k + 3 ≤ i + j) :
    JetBound U k (fun n z => f n z * g n z) := by
  induction k generalizing i j f g with
  | zero =>
    by_cases hi : 2 ≤ i
    · exact product_order_zero hf hg hU hi
    · exact (product_order_zero hg hf hU (by omega)).congr hU (fun _ _ _ => mul_comm _ _)
  | succ k ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        apply succ (ih hf hg (by omega) (by omega) (by omega) |>.mono (Nat.zero_le k))
        intro v
        have hfg := ih hf (hg.first v) (by omega) (by omega) (by omega)
        have hgf := ih hg (hf.first v) (by omega) (by omega) (by omega)
        apply (hfg.add hgf hU).congr hU
        intro n z hz
        change _ = fderiv ℝ (f n * g n) z v
        rw [fderiv_mul ((hf.1 n z hz).differentiableAt (by simp))
          ((hg.1 n z hz).differentiableAt (by simp))]
        simp only [add_apply,smul_apply,smul_eq_mul]

/-- On a complex chart, the uniform local L² jet bounds of order at
least three are closed under multiplication of two varying sequences. -/
theorem mul_jet (hf : JetBound U k f) (hg : JetBound U k g) (hU : IsOpen U) (hk : 3 ≤ k) :
    JetBound U k (fun n z => f n z * g n z) :=
  mul_jet_le hf hg hU le_rfl le_rfl (Nat.add_le_add_left hk k)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet.JetBound
end
