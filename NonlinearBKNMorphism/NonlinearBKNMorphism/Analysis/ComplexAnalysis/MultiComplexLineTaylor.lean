import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexMean
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Taylor summation on a complex affine line -/

noncomputable section

open Complex Metric Set Filter
open scoped ContDiff NNReal ENNReal Topology

namespace NonlinearHodge.PaperGeometry.MultiComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- The derivatives of the restriction of a smooth map to a complex line are
the diagonal evaluations of its Fréchet derivatives. -/
theorem iteratedFDeriv_line {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℂ ∞ f U) {x : E} (hx : x ∈ U) (v : E) (n : ℕ) :
    iteratedFDeriv ℂ n (fun z : ℂ => f (x + z • v)) 0 (fun _ => 1) =
      iteratedFDeriv ℂ n f x (fun _ => v) := by
  let L : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  let T : E → E := fun y => x + y
  let S := T ⁻¹' U
  have hT : ContDiff ℂ ∞ T := contDiff_const.add contDiff_id
  have hS : IsOpen S := hU.preimage hT.continuous
  have hL : IsOpen (L ⁻¹' S) := hS.preimage L.continuous
  have h0 : L 0 ∈ S := by simpa [S,T] using hx
  have htrans : ContDiffOn ℂ ∞ (f ∘ T) S :=
    hf.comp hT.contDiffOn (fun _ h => h)
  have chain := L.iteratedFDerivWithin_comp_right htrans hS.uniqueDiffOn hL.uniqueDiffOn
    h0 (i := n) (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤))
  rw [iteratedFDerivWithin_of_isOpen n hL h0, iteratedFDerivWithin_of_isOpen n hS h0] at chain
  have h := congrArg (fun m : ContinuousMultilinearMap ℂ (fun _ : Fin n => ℂ) F =>
    m (fun _ => 1)) chain
  simpa [Function.comp_def, L, T, iteratedFDeriv_comp_add_left] using h

/-- Taylor coefficients on each line use the derivatives of the full map.
The result uses only smoothness on the open set containing the closed disk. -/
theorem hasSum_line_of_disk {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℂ ∞ f U) (x v : E) {R : ℝ≥0} (hR : 1 < R)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ R → x + z • v ∈ U) :
    HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f x (fun _ => v))
      (f (x + v)) := by
  let g := fun z : ℂ => f (x + z • v)
  have hline : Differentiable ℂ (fun z : ℂ => x + z • v) :=
    (differentiable_const x).add (differentiable_id.smul_const v)
  have hg : DifferentiableOn ℂ g (closedBall 0 R) :=
    (hf.differentiableOn (by simp)).comp hline.differentiableOn
      (fun z hz => hdisk z (by simpa [mem_closedBall] using hz))
  have hpow := hg.hasFPowerSeriesOnBall (zero_lt_one.trans hR)
  have hmem : (1:ℂ) ∈ Metric.eball 0 (R : ℝ≥0∞) := by
    rw [Metric.mem_eball, edist_nndist]
    simpa using hR
  have hx : x ∈ U := by simpa using hdisk 0 (by simp)
  have hsum := hpow.hasSum_iteratedFDeriv hmem
  simpa only [g, iteratedFDeriv_line hU hf hx v, zero_add, one_smul] using hsum

theorem hasSum_line {f : E → F} {x v : E} {r : ℝ}
    (hf : ContDiffOn ℂ ∞ f (ball x r)) (hv : ‖v‖ < r) :
    HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f x (fun _ => v))
      (f (x + v)) := by
  have hr : 0 < r := (norm_nonneg _).trans_lt hv
  obtain ⟨R, hR, hRv⟩ : ∃ R : ℝ, 1 < R ∧ R * ‖v‖ < r := by
    by_cases h : v = 0
    · exact ⟨2, by norm_num, by simpa [h] using hr⟩
    · have hp := norm_pos_iff.mpr h
      obtain ⟨R, h₁, h₂⟩ := exists_between (show 1 < r / ‖v‖ by
        rwa [lt_div_iff₀ hp, one_mul])
      exact ⟨R, h₁, (lt_div_iff₀ hp).mp h₂⟩
  let R' : ℝ≥0 := ⟨R, (zero_lt_one.trans hR).le⟩
  apply hasSum_line_of_disk isOpen_ball hf x v (R := R') (show (1:ℝ) < R from hR)
  intro z hz
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
  exact (mul_le_mul_of_nonneg_right hz (norm_nonneg v)).trans_lt hRv

end NonlinearHodge.PaperGeometry.MultiComplex
