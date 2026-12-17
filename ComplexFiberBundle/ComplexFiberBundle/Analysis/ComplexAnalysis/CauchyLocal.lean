import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import ComplexFiberBundle.Analysis.ComplexAnalysis.CauchyReproducing

/-! # Local scalar Dolbeault primitives on a complex curve -/

open Set
open scoped ContDiff

namespace NonlinearHodge.PaperGeometry.CauchyTransform

/-- Smooth scalar data on any open set in one complex dimension admit a
smooth local primitive. The primitive can be chosen smooth on the plane. -/
theorem exists_local_primitive {O : Set ℂ} (openO : IsOpen O) (g : ℂ → ℂ)
    (hg : ContDiffOn ℝ ∞ g O) {x : ℂ} (hx : x ∈ O) :
    ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ ∃ u : ℂ → ℂ,
      ContDiff ℝ ∞ u ∧ ∀ z ∈ U, LocalDolbeault.dbar u z 1 = g z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp openO x hx
  let χ : ContDiffBump x :=
    ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let G : ℂ → ℂ := fun z => χ z • g z
  have supportχ : tsupport (χ : ℂ → ℝ) ⊆ O := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show ε / 2 < ε by linarith)).trans hball
  have smoothG : ContDiff ℝ ∞ G := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ O
    · exact χ.contDiffAt.smul (hg.contDiffAt (openO.mem_nhds hz))
    · have hout : z ∉ tsupport (χ : ℂ → ℝ) := fun h => hz (supportχ h)
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hout] with w hw
      have hzχ : χ w = 0 := by
        apply not_not.mp
        exact fun hn => hw (subset_closure hn)
      simp [G, hzχ]
  have compactG : HasCompactSupport G := by
    apply χ.hasCompactSupport.mono
    intro z hz
    exact fun h => hz (by simp [G, h])
  have smoothU : ContDiff ℝ ∞ (transform cauchyKernel G) :=
    compactG.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
      locallyIntegrable_cauchyKernel smoothG
  refine ⟨Metric.ball x (ε / 4), Metric.isOpen_ball, Metric.mem_ball_self (by positivity),
    (Metric.ball_subset_ball (by linarith)).trans hball,
    transform cauchyKernel G, smoothU, ?_⟩
  intro z hz
  rw [dbar_cauchy_eq G (smoothG.of_le (by simp)) compactG z]
  have hχ : χ z = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  simp [G, hχ]

end NonlinearHodge.PaperGeometry.CauchyTransform
