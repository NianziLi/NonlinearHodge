import NonlinearBKNMorphism.Geometry.Correspondence.AverageCompactness

/-!
# Compactness with an affine antiholomorphic derivative

Subtract the prescribed smooth term before applying local holomorphic
compactness. The limiting scalar is reintroduced in the integral norm,
so no uniform convergence of the original sequence is required.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy.AveragingKernel

open MeasureTheory Metric Filter Set Vanishing.Scalar
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open scoped Pointwise Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E]

private theorem bar_zero_of_holomorphic {u : E → ℂ} {y : E} (h : DifferentiableAt ℂ u y) :
    barPart (fderiv ℝ u y) = 0 := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  apply ContinuousLinearMap.ext
  intro v
  rw [barPart_apply]
  change (fderiv ℂ u y v + Complex.I * fderiv ℂ u y (Complex.I • v)) / 2 = 0
  rw [map_smul, smul_eq_mul, ← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel, zero_div]

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {r : ℝ} (k : AveragingKernel μ r)

local instance : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E

omit [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] in
private theorem compact_subset_thickening {K : Set E} (hr : 0 < r) :
    K ⊆ K + closedBall 0 r := by
  intro y hy
  exact ⟨y, hy, 0, mem_closedBall_self hr.le, add_zero y⟩

include k in
/-- The limit is the sum of a holomorphic function and the prescribed
smooth term scaled by the limiting real coefficient. -/
theorem affine_compactness_decomposition (hr : 0 < r) (x : E) (f : ℕ → E → ℂ)
    (φ : E → ℂ) (t : ℕ → ℝ) (a : ℝ) (l : Ultrafilter ℕ) (C : ℝ)
    (hf : ∀ n, ∀ y ∈ closedBall x r + closedBall 0 r, ContDiffAt ℝ ∞ (f n) y)
    (hφ : ∀ y ∈ closedBall x r + closedBall 0 r, ContDiffAt ℝ ∞ φ y)
    (ht : ∀ n, t n ∈ Ioc 0 1) (ha : Tendsto t (l : Filter ℕ) (𝓝 a))
    (hb : ∀ n, (∫ y in closedBall x r + closedBall 0 r, ‖f n y‖ ∂μ) ≤ C)
    (hz : Tendsto (fun n => ∫ y in closedBall x r + closedBall 0 r,
      ‖barPart (fderiv ℝ (f n) y) - t n • barPart (fderiv ℝ φ y)‖ ∂μ)
      (l : Filter ℕ) (𝓝 0)) :
    ∃ u : E → ℂ, DifferentiableOn ℂ u (ball x r) ∧ ContinuousOn u (closedBall x r) ∧
      Tendsto (fun n => ∫ y in closedBall x r, ‖f n y - (u y + a • φ y)‖ ∂μ)
        (l : Filter ℕ) (𝓝 0) := by
  let K := closedBall x r
  let J := K + closedBall 0 r
  let H (n : ℕ) := f n - t n • φ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hJ : IsCompact J := hK.add (isCompact_closedBall _ _)
  have hs : K ⊆ J := compact_subset_thickening hr
  have hφc : ContinuousOn φ J := fun _ hy => (hφ _ hy).continuousAt.continuousWithinAt
  have hH (n : ℕ) (y : E) (hy : y ∈ J) : ContDiffAt ℝ 1 (H n) y :=
    ((hf n y hy).sub ((hφ y hy).const_smul (t n))).of_le (by simp)
  have hB (n : ℕ) : (∫ y in J, ‖H n y‖ ∂μ) ≤ C + ∫ y in J, ‖φ y‖ ∂μ := by
    have hfc : ContinuousOn (f n) J := fun _ hy => (hf n _ hy).continuousAt.continuousWithinAt
    have hi := hfc.norm.integrableOn_compact (μ := μ) hJ
    have hj := hφc.norm.integrableOn_compact (μ := μ) hJ
    apply le_trans _ (add_le_add_left (hb n) _)
    rw [← integral_add hi hj]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hi.add hj)
    exact Eventually.of_forall fun y => by
      change ‖f n y - t n • φ y‖ ≤ ‖f n y‖ + ‖φ y‖
      apply norm_sub_le_of_le le_rfl
      rw [norm_smul, Real.norm_of_nonneg (ht n).1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) (ht n).2
  have hZ : Tendsto (fun n => ∫ y in J, ‖barPart (fderiv ℝ (H n) y)‖ ∂μ)
      (l : Filter ℕ) (𝓝 0) := by
    apply hz.congr'
    apply Eventually.of_forall
    intro n
    apply setIntegral_congr_fun hJ.measurableSet
    intro y hy
    have df := (hf n y hy).differentiableAt (by simp)
    have dφ := (hφ y hy).differentiableAt (by simp)
    change ‖barPart (fderiv ℝ (f n) y) - t n • barPart (fderiv ℝ φ y)‖ =
      ‖barPart (fderiv ℝ (f n - t n • φ) y)‖
    rw [fderiv_sub df (dφ.const_smul _), fderiv_const_smul dφ]
    simp only [← barPartCLM_apply, map_sub, map_smul]
  obtain ⟨u, hu, hc, hlim⟩ := k.average_compactness hr x H l
    (C + ∫ y in J, ‖φ y‖ ∂μ) hH hB hZ
  refine ⟨u, hu, hc, ?_⟩
  have h₀ := hlim.add ((ha.sub_const a).norm.mul_const (∫ y in K, ‖φ y‖ ∂μ))
  rw [sub_self, norm_zero, zero_mul, add_zero] at h₀
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀
    (fun _ => integral_nonneg fun _ => norm_nonneg _)
  intro n
  have hnc : ContinuousOn (H n) K :=
    fun _ hy => (hH n _ (hs hy)).continuousAt.continuousWithinAt
  have hi : IntegrableOn (fun y => ‖H n y - u y‖) K μ :=
    (hnc.sub hc).norm.integrableOn_compact hK
  have hj := ((hφc.mono hs).norm.integrableOn_compact (μ := μ) hK).const_mul ‖t n - a‖
  change (∫ y in K, ‖f n y - (u y + a • φ y)‖ ∂μ) ≤
    (∫ y in K, ‖H n y - u y‖ ∂μ) + ‖t n - a‖ * ∫ y in K, ‖φ y‖ ∂μ
  rw [← integral_const_mul, ← integral_add hi hj]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hi.add hj)
  exact Eventually.of_forall fun y => by
    change ‖f n y - (u y + a • φ y)‖ ≤ ‖f n y - t n • φ y - u y‖ + ‖t n - a‖ * ‖φ y‖
    have he : f n y - (u y + a • φ y) =
        (f n y - t n • φ y - u y) + (t n - a) • φ y := by rw [sub_smul]; abel
    rw [he, ← norm_smul]
    exact norm_add_le _ _

include k in
/-- The limiting function is smooth in the interior and solves the
prescribed inhomogeneous equation there. -/
theorem affine_compactness (hr : 0 < r) (x : E) (f : ℕ → E → ℂ)
    (φ : E → ℂ) (t : ℕ → ℝ) (a : ℝ) (l : Ultrafilter ℕ) (C : ℝ)
    (hf : ∀ n, ∀ y ∈ closedBall x r + closedBall 0 r, ContDiffAt ℝ ∞ (f n) y)
    (hφ : ∀ y ∈ closedBall x r + closedBall 0 r, ContDiffAt ℝ ∞ φ y)
    (ht : ∀ n, t n ∈ Ioc 0 1) (ha : Tendsto t (l : Filter ℕ) (𝓝 a))
    (hb : ∀ n, (∫ y in closedBall x r + closedBall 0 r, ‖f n y‖ ∂μ) ≤ C)
    (hz : Tendsto (fun n => ∫ y in closedBall x r + closedBall 0 r,
      ‖barPart (fderiv ℝ (f n) y) - t n • barPart (fderiv ℝ φ y)‖ ∂μ)
      (l : Filter ℕ) (𝓝 0)) :
    ∃ g : E → ℂ, (∀ z ∈ ball x r, ContDiffAt ℝ ∞ g z ∧
      barPart (fderiv ℝ g z) = a • barPart (fderiv ℝ φ z)) ∧
      ContinuousOn g (closedBall x r) ∧
      Tendsto (fun n => ∫ z in closedBall x r, ‖f n z - g z‖ ∂μ) (l : Filter ℕ) (𝓝 0) := by
  obtain ⟨u, hu, hc, hlim⟩ := k.affine_compactness_decomposition hr x f φ t a l C hf hφ ht ha hb hz
  have hs : closedBall x r ⊆ closedBall x r + closedBall 0 r := compact_subset_thickening hr
  have hφc : ContinuousOn φ (closedBall x r) :=
    fun _ hy => (hφ _ (hs hy)).continuousAt.continuousWithinAt
  refine ⟨u + a • φ, ?_, hc.add (hφc.const_smul a), hlim⟩
  intro z hz'
  have h₁ := (differentiableOn_contDiffOn_real isOpen_ball hu).contDiffAt
    (isOpen_ball.mem_nhds hz')
  have h₂ := hφ z (hs (ball_subset_closedBall hz'))
  refine ⟨h₁.add (h₂.const_smul a), ?_⟩
  have dφ := h₂.differentiableAt (by simp)
  have du := hu.differentiableAt (isOpen_ball.mem_nhds hz')
  rw [fderiv_add (h₁.differentiableAt (by simp)) (dφ.const_smul _), fderiv_const_smul dφ,
    ← barPartCLM_apply, map_add, map_smul, barPartCLM_apply, bar_zero_of_holomorphic du, zero_add]
  rfl

include k in
/-- When the scalar tends to zero, the limiting function is holomorphic. -/
theorem affine_compactness_zero (hr : 0 < r) (x : E) (f : ℕ → E → ℂ)
    (φ : E → ℂ) (t : ℕ → ℝ) (l : Ultrafilter ℕ) (C : ℝ)
    (hf : ∀ n, ∀ y ∈ closedBall x r + closedBall 0 r, ContDiffAt ℝ ∞ (f n) y)
    (hφ : ∀ y ∈ closedBall x r + closedBall 0 r, ContDiffAt ℝ ∞ φ y)
    (ht : ∀ n, t n ∈ Ioc 0 1) (ha : Tendsto t (l : Filter ℕ) (𝓝 0))
    (hb : ∀ n, (∫ y in closedBall x r + closedBall 0 r, ‖f n y‖ ∂μ) ≤ C)
    (hz : Tendsto (fun n => ∫ y in closedBall x r + closedBall 0 r,
      ‖barPart (fderiv ℝ (f n) y) - t n • barPart (fderiv ℝ φ y)‖ ∂μ)
      (l : Filter ℕ) (𝓝 0)) :
    ∃ g : E → ℂ, DifferentiableOn ℂ g (ball x r) ∧ ContinuousOn g (closedBall x r) ∧
      Tendsto (fun n => ∫ z in closedBall x r, ‖f n z - g z‖ ∂μ) (l : Filter ℕ) (𝓝 0) := by
  simpa only [zero_smul, add_zero] using
    k.affine_compactness_decomposition hr x f φ t 0 l C hf hφ ht ha hb hz

end NonlinearBKNMorphism.ProjectiveMonodromy.AveragingKernel
