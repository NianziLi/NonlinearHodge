import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexJacobian
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexCauchyEstimate
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexFactorial
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexLineTaylor

/-! # Convergence of the complex Fréchet Taylor series -/

noncomputable section

open Set Filter Metric
open scoped ContDiff Topology NNReal ENNReal

namespace NonlinearHodge.PaperGeometry.MultiComplexRegularity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : E → F} {x : E} {R M : ℝ}

/-- Iterate the first derivative Cauchy estimate on concentric balls. Each
derivative uses a radius of `R / n`, leaving the centre after `n` steps. -/
private theorem iterated_cauchy_bound (hR : 0 < R) (hM : 0 ≤ M)
    (bound : ∀ y ∈ closedBall x R, ‖f y‖ ≤ M)
    (step : ∀ (k : ℕ) (y : E) (d C : ℝ), 0 < d → 0 ≤ C →
      closedBall y d ⊆ closedBall x R →
      (∀ z ∈ closedBall y d, ‖iteratedFDeriv ℂ k f z‖ ≤ C) →
      ‖iteratedFDeriv ℂ (k+1) f y‖ ≤ C / d) (n : ℕ) :
    ‖iteratedFDeriv ℂ n f x‖ ≤ M * ((n : ℝ) / R) ^ n := by
  by_cases hn : n = 0
  · subst n
    simpa using bound x (mem_closedBall_self hR.le)
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let d := R / (n : ℝ)
  have hd : 0 < d := div_pos hR hnpos
  have h : ∀ k : ℕ, ∀ y : E, dist y x ≤ R - (k : ℝ) * d →
      ‖iteratedFDeriv ℂ k f y‖ ≤ M * d⁻¹ ^ k := by
    intro k
    induction k with
    | zero =>
      intro y hy
      simpa using bound y (by simpa using hy)
    | succ k ih =>
      intro y hy
      have hball : ∀ z ∈ closedBall y d, dist z x ≤ R - (k : ℝ) * d := by
        intro z hz
        have ht := dist_triangle z y x
        have hz' := mem_closedBall.mp hz
        push_cast at hy
        linarith
      have sub : closedBall y d ⊆ closedBall x R := by
        intro z hz
        apply mem_closedBall.mpr
        exact (hball z hz).trans (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hd.le))
      calc
        _ ≤ (M * d⁻¹ ^ k) / d := step k y d _ hd (by positivity) sub
          (fun z hz => ih z (hball z hz))
        _ = _ := by rw [pow_succ, div_eq_mul_inv]; ring
  have hcenter : dist x x ≤ R - (n : ℝ) * d := by
    simp only [dist_self, d]
    rw [show (n : ℝ) * (R / n) = R by field_simp]
    exact sub_nonneg.mpr le_rfl
  simpa only [d, inv_div] using h n x hcenter

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]

/-- Complex differentiability on an open set gives a norm-convergent
Fréchet power series about each point of that set. -/
theorem differentiableOn_analyticOnNhd {U : Set E} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U := by
  have hsm := differentiableOn_contDiffOn_complex hU hf
  intro x hx
  let M := ‖f x‖ + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have neigh : U ∩ {y | ‖f y‖ < M} ∈ 𝓝 x := by
    apply inter_mem (hU.mem_nhds hx)
    exact ((hf.differentiableAt (hU.mem_nhds hx)).continuousAt.norm.tendsto)
      (isOpen_Iio.mem_nhds (show ‖f x‖ < M by dsimp [M]; linarith))
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp neigh
  have iterBound (n : ℕ) :
      ‖iteratedFDeriv ℂ n f x‖ ≤ M * ((n : ℝ) / R) ^ n := by
    apply iterated_cauchy_bound hR hM (fun y hy => (hball hy).2.le)
    intro k y d C hd hC sub hsup
    rw [← norm_fderiv_iteratedFDeriv]
    apply norm_fderiv_le_of_sphere hd hC
    · intro z hz
      have hsmooth : ContDiffAt ℂ ∞ f z := hsm.contDiffAt (hU.mem_nhds (hball (sub hz)).1)
      exact (hsmooth.iteratedFDeriv_right (i := k) (m := ∞) (by exact_mod_cast (le_top : (⊤ : ℕ∞) + k ≤ ⊤))).differentiableAt (by simp)
    · intro z hz
      exact hsup z (sphere_subset_closedBall hz)
  let p : FormalMultilinearSeries ℂ E F := fun n => (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f x
  let ρ : ℝ≥0 := ⟨R / Real.exp 1, (div_pos hR (Real.exp_pos _)).le⟩
  refine ⟨p, (ρ : ℝ≥0∞), p.le_radius_of_bound M ?_, ?_, ?_⟩
  · intro n
    dsimp only [p, ρ]
    rw [norm_smul ((n.factorial : ℂ)⁻¹) (iteratedFDeriv ℂ n f x), norm_inv, Complex.norm_natCast]
    exact cauchy_coefficient_bound n hR hM (iterBound n)
  · exact ENNReal.coe_pos.mpr (show 0 < R / Real.exp 1 from div_pos hR (Real.exp_pos _))
  · intro v hv
    have hv' : ‖v‖ < (ρ : ℝ) := by
      simpa [Metric.mem_eball, edist_eq_enorm_sub, enorm_lt_coe] using hv
    have hρ : (ρ : ℝ) ≤ R := (div_le_self hR.le ((Real.one_le_exp_iff).mpr (by norm_num)))
    exact MultiComplex.hasSum_line (hsm.mono (fun y hy => (hball (ball_subset_closedBall hy)).1))
      (hv'.trans_le hρ)

end NonlinearHodge.PaperGeometry.MultiComplexRegularity
