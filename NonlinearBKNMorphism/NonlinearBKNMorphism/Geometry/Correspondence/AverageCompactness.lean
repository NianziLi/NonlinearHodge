import NonlinearBKNMorphism.Geometry.Correspondence.HolomorphicLimit
import NonlinearBKNMorphism.Geometry.Correspondence.AverageDefect
import NonlinearBKNMorphism.Geometry.Correspondence.AverageDerivatives

/-!
# Holomorphic compactness from local integral bounds

A fixed convolution kernel gives a bounded Lipschitz family. Compactness
of the closed disks of values gives a pointwise limit along the prescribed
ultrafilter, and the Lipschitz bound makes the convergence uniform on
compact sets. Both the convolution error and the antiholomorphic
differential of the averages tend to zero.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open MeasureTheory Metric Filter Set Vanishing.Scalar
open scoped Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- A uniformly bounded family with a common Lipschitz constant converges
uniformly on a compact set along any given ultrafilter. -/
theorem uniform_limit_of_ultrafilter {K : Set E} (hK : IsCompact K)
    (l : Ultrafilter ℕ) (u : ℕ → E → ℂ) (B : ℝ)
    (hb : ∀ n x, x ∈ K → ‖u n x‖ ≤ B)
    (hl : ∀ n x, x ∈ K → ∀ y ∈ K, ‖u n y - u n x‖ ≤ B * ‖y - x‖) :
    ∃ f : E → ℂ, TendstoUniformlyOn u f (l : Filter ℕ) K := by
  classical
  have hp (x : E) : ∃ b : ℂ, x ∈ K → Tendsto (fun n => u n x) (l : Filter ℕ) (𝓝 b) := by
    by_cases hx : x ∈ K
    · have hm : (↑(l.map (fun n => u n x)) : Filter ℂ) ≤ 𝓟 (closedBall 0 B) := by
        rw [Ultrafilter.coe_map, le_principal_iff]
        change ∀ᶠ n in (l : Filter ℕ), u n x ∈ closedBall 0 B
        exact Eventually.of_forall fun n => mem_closedBall_zero_iff.mpr (hb n x hx)
      obtain ⟨b, _, h⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds _ hm
      rw [Ultrafilter.coe_map] at h
      exact ⟨b, fun _ => h⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose f hf using hp
  have hlim (x : E) (hx : x ∈ K) (y : E) (hy : y ∈ K) :
      ‖f y - f x‖ ≤ B * ‖y - x‖ :=
    le_of_tendsto' ((hf y hy).sub (hf x hx)).norm fun n => hl n x hx y hy
  refine ⟨f, (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp ?_⟩
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε x hx
  let V := {y | B * ‖y - x‖ < ε / 3}
  have hv : V ∈ 𝓝 x := by
    have h : Continuous (fun y => B * ‖y - x‖) := by fun_prop
    exact (isOpen_lt h continuous_const).mem_nhds (by simp; positivity)
  refine ⟨V ∩ K, by rw [inter_comm]; exact inter_mem_nhdsWithin K hv, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hf x hx) (ε / 3) (by positivity)] with n hn y hy
  have h₁ := (hlim x hx y hy.2).trans_lt (show B * ‖y - x‖ < ε / 3 from hy.1)
  have h₂ := (hl n x hx y hy.2).trans_lt (show B * ‖y - x‖ < ε / 3 from hy.1)
  rw [← dist_eq_norm] at h₁ h₂
  rw [dist_comm]
  exact (dist_triangle (u n y) (u n x) (f y)).trans_lt
    (by linarith [dist_triangle (u n x) (f x) (f y), dist_comm (f x) (f y)])

/-- Uniform convergence on a compact set controls its integral even when
the index filter does not admit a countable basis. -/
theorem integral_norm_tendsto [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] {K : Set E} (hK : IsCompact K)
    {u : ℕ → E → ℂ} {f : E → ℂ} {l : Filter ℕ} (hu : TendstoUniformlyOn u f l K) :
    Tendsto (fun n => ∫ x in K, ‖u n x - f x‖ ∂μ) l (𝓝 0) := by
  let _ : IsFiniteMeasure (μ.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hm : 0 ≤ μ.real K := ENNReal.toReal_nonneg
  let δ := ε / (μ.real K + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with n hn
  have h₀ : 0 ≤ ∫ x in K, ‖u n x - f x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h₀]
  refine lt_of_le_of_lt (b := ∫ _x in K, δ ∂μ) ?_ ?_
  · apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const _)
    filter_upwards [ae_restrict_mem (μ := μ) hK.measurableSet] with x hx
    simpa only [dist_comm (f x), dist_eq_norm] using (hn x hx).le
  · rw [setIntegral_const, smul_eq_mul]
    have he : (μ.real K + 1) * δ = ε := mul_div_cancel₀ ε (by positivity)
    linarith

namespace AveragingKernel

variable [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {r : ℝ} (k : AveragingKernel μ r)

local instance : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E

private theorem avg_uniform_limit {K : Set E} (hK : IsCompact K)
    (hr : 0 < r) (g : ℕ → E → ℂ) (l : Ultrafilter ℕ) (C : ℝ)
    (h : ∀ n, ∀ y ∈ K + closedBall 0 r, ContDiffAt ℝ 1 (g n) y)
    (hb : ∀ n, (∫ y in K + closedBall 0 r, ‖g n y‖ ∂μ) ≤ C) :
    ∃ f : E → ℂ, TendstoUniformlyOn (fun n => k.avg (g n)) f (l : Filter ℕ) K := by
  apply uniform_limit_of_ultrafilter hK l _ (k.bound * C)
  · intro n x hx
    exact (k.norm_avg_le hr hK (h n) hx).trans (mul_le_mul_of_nonneg_left (hb n) k.bound_pos.le)
  · intro n x hx y hy
    rw [mul_right_comm]
    exact (k.norm_avg_sub_le hr hK (h n) hx hy).trans
      (mul_le_mul_of_nonneg_left (hb n) (mul_nonneg k.bound_pos.le (norm_nonneg _)))

private theorem avg_holomorphic_limit (hr : 0 < r) (x : E)
    {g : ℕ → E → ℂ} {l : Filter ℕ} [l.NeBot] {f : E → ℂ}
    (h : ∀ n, ∀ y ∈ closedBall x r + closedBall 0 r, ContDiffAt ℝ 1 (g n) y)
    (hz : Tendsto (fun n => ∫ y in closedBall x r + closedBall 0 r,
      ‖barPart (fderiv ℝ (g n) y)‖ ∂μ) l (𝓝 0))
    (hf : TendstoUniformlyOn (fun n => k.avg (g n)) f l (closedBall x r)) :
    DifferentiableOn ℂ f (ball x r) := by
  apply holomorphic_limit isOpen_ball
    (fun n _ hy => k.contDiffAt_avg hr (h n) (ball_subset_closedBall hy))
    (hf.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hb := hz.const_mul k.bound
  rw [mul_zero] at hb
  filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn y hy
  rw [Pi.zero_apply, dist_zero_left]
  exact (k.norm_bar_le hr (isCompact_closedBall x r) (h n)
    (ball_subset_closedBall hy)).trans_lt hn

include k in
/-- Local compactness in integral norm with a holomorphic limit on the
open ball. The same ultrafilter can be used in every coordinate chart. -/
theorem average_compactness (hr : 0 < r) (x : E) (g : ℕ → E → ℂ)
    (l : Ultrafilter ℕ) (C : ℝ)
    (h : ∀ n, ∀ y ∈ closedBall x r + closedBall 0 r, ContDiffAt ℝ 1 (g n) y)
    (hb : ∀ n, (∫ y in closedBall x r + closedBall 0 r, ‖g n y‖ ∂μ) ≤ C)
    (hz : Tendsto (fun n => ∫ y in closedBall x r + closedBall 0 r,
      ‖barPart (fderiv ℝ (g n) y)‖ ∂μ) (l : Filter ℕ) (𝓝 0)) :
    ∃ f : E → ℂ, DifferentiableOn ℂ f (ball x r) ∧ ContinuousOn f (closedBall x r) ∧
      Tendsto (fun n => ∫ y in closedBall x r, ‖g n y - f y‖ ∂μ) (l : Filter ℕ) (𝓝 0) := by
  let K := closedBall x r
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨f, hf⟩ := k.avg_uniform_limit hK hr g l C h hb
  have hc (n) : ContinuousOn (k.avg (g n)) K :=
    fun _ hy => (k.contDiffAt_avg hr (h n) hy).continuousAt.continuousWithinAt
  have hfc := hf.continuousOn (Eventually.of_forall hc).frequently
  refine ⟨f, k.avg_holomorphic_limit hr x h hz hf, hfc, ?_⟩
  have h₀ := (hz.const_mul r).add (integral_norm_tendsto μ hK hf)
  rw [mul_zero, add_zero] at h₀
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀
    (fun _ => integral_nonneg fun _ => norm_nonneg _)
  intro n
  have hg : ContinuousOn (g n) K := by
    intro y hy
    have hm : y ∈ K + closedBall 0 r := by
      simpa only [add_zero] using add_mem_add hy
        (show (0 : E) ∈ closedBall (0 : E) r from mem_closedBall_self hr.le)
    exact (h n y hm).continuousAt.continuousWithinAt
  have hi : IntegrableOn (fun y => ‖k.avg (g n) y - g n y‖) K μ :=
    ((hc n).sub hg).norm.integrableOn_compact hK
  have hj : IntegrableOn (fun y => ‖k.avg (g n) y - f y‖) K μ :=
    ((hc n).sub hfc).norm.integrableOn_compact hK
  apply le_trans _ (add_le_add_left (k.avg_defect_bound (g n) hK hr (h n)) _)
  rw [← integral_add hi hj]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hi.add hj)
  exact Eventually.of_forall fun y => by
    change ‖g n y - f y‖ ≤ ‖k.avg (g n) y - g n y‖ + ‖k.avg (g n) y - f y‖
    rw [norm_sub_rev (k.avg (g n) y) (g n y)]
    simpa only [dist_eq_norm] using dist_triangle (g n y) (k.avg (g n) y) (f y)

end AveragingKernel
end NonlinearBKNMorphism.ProjectiveMonodromy
