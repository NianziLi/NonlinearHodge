import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! # Radial mollifiers and local truncations in an inner-product model -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.MultiComplexRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth normalized kernel depending only on the norm. The specified
radius can be arbitrarily small. -/
theorem exists_radial_kernel [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {r : ℝ} (hr : 0 < r) :
    ∃ κ : E → ℝ, ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧
      Function.support κ ⊆ ball 0 r ∧ (∀ x y : E, ‖x‖ = ‖y‖ → κ x = κ y) ∧
      ∫ x, κ x ∂μ = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨r ^ 2 / 2, r ^ 2, by positivity,
    by nlinarith [sq_pos_of_pos hr]⟩
  let g : E → ℝ := fun x => b (‖x‖ ^ 2)
  have hg : ContDiff ℝ ∞ g := b.contDiff.comp (contDiff_norm_sq ℝ)
  have hs : Function.support g ⊆ ball 0 r := by
    intro x hx
    have h : ‖x‖ ^ 2 ∈ Function.support (b : ℝ → ℝ) := hx
    rw [b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h
    change ‖x‖ ^ 2 < r ^ 2 at h
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg x]
  have hc : HasCompactSupport g :=
    (isCompact_closedBall (0 : E) r).of_isClosed_subset isClosed_closure
      (closure_minimal (hs.trans ball_subset_closedBall) isClosed_closedBall)
  have hzero : g 0 = 1 := by
    change b (‖(0 : E)‖ ^ 2) = 1
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  have hμ : 0 < ∫ x, g x ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero hg.continuous (hg.continuous.integrable_of_hasCompactSupport hc)
      (fun x => b.nonneg) (hzero.trans_ne one_ne_zero)
  refine ⟨fun x => g x / ∫ y, g y ∂μ, hg.div_const _, hc.mono ?_, ?_, ?_, ?_⟩
  · intro x hx h
    exact hx (by simp [h])
  · intro x hx
    apply hs
    exact fun h => hx (by simp [h])
  · intro x y h
    simp only [g, h]
  · rw [integral_div, div_self hμ.ne']

/-- Cut off continuous data away from a relatively compact ball, preserving
the function on the inner ball. -/
theorem exists_compact_cutoff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} (hΩ : IsOpen Ω) (f : E → F) (hf : ContinuousOn f Ω)
    (x : E) {r : ℝ} (hr : 0 < r) (hB : closedBall x (2*r) ⊆ Ω) :
    ∃ g : E → F, Continuous g ∧ HasCompactSupport g ∧ EqOn g f (closedBall x r) := by
  let b : ContDiffBump x := ⟨r, 2*r, hr, by linarith⟩
  let g : E → F := fun z => b z • f z
  have hb : tsupport (b : E → ℝ) ⊆ Ω := by
    rw [b.tsupport_eq]
    exact hB
  refine ⟨g, continuous_iff_continuousAt.mpr ?_, b.hasCompactSupport.smul_right, ?_⟩
  · intro z
    by_cases hz : z ∈ Ω
    · exact b.continuous.continuousAt.smul (hf.continuousAt (hΩ.mem_nhds hz))
    · have hout : z ∉ tsupport (b : E → ℝ) := fun h => hz (hb h)
      apply (continuousAt_const (y := (0 : F))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hout] with w hw
      have h : b w = 0 := not_not.mp (fun hn => hw (subset_closure hn))
      simp [g, h]
  · exact fun z hz => by simp [g, b.one_of_mem_closedBall hz]

end NonlinearHodge.PaperGeometry.MultiComplexRegularity
