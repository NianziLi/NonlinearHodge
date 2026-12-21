import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff

namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A cutoff with a collar separating its support from the boundary of the chart. -/
theorem existsJetCutoff (x : E) {r : ℝ} (hr : 0 < r) :
    ∃ η : E → ℝ, ContDiff ℝ ∞ η ∧ (∀ z ∈ ball x (2*r), η z = 1) ∧
      tsupport η ⊆ ball x (3*r) ∧ ∀ z, 0 ≤ η z ∧ η z ≤ 1 := by
  let η : ContDiffBump x := ⟨2*r,5*r/2,by linarith,by linarith⟩
  refine ⟨η,η.contDiff,fun z hz => η.one_of_mem_closedBall (ball_subset_closedBall hz),
    ?_,fun z => ⟨η.nonneg,η.le_one⟩⟩
  rw [η.tsupport_eq]
  exact closedBall_subset_ball (show 5*r/2 < 3*r by linarith)

/-- Multiplication by the cutoff extends a chartwise jet to a globally smooth
compactly supported field, irrespective of its values outside the chart. -/
theorem jetCutoff_smooth [FiniteDimensional ℝ E] (x : E) {r : ℝ} (_hr : 0 < r)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ ball x (3*r))
    {B : E → V} (hB : ContDiffOn ℝ ∞ B (ball x (3*r))) :
    ContDiff ℝ ∞ (fun z => η z • B z) ∧ HasCompactSupport (fun z => η z • B z) := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport η
    · have hm : z ∈ ball x (3*r) :=
        hs hz
      exact hη.contDiffAt.smul (hB.contDiffAt (isOpen_ball.mem_nhds hm))
    apply (contDiffAt_const (c := (0:V))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hz] with y hy
    have he : η y = 0 := by
      by_contra h
      exact hy (subset_closure (show y ∈ Function.support η from h))
    rw [he,zero_smul]
  · let := FiniteDimensional.proper ℝ E
    have hc : HasCompactSupport η := (isCompact_closedBall x (3*r)).of_isClosed_subset
      (isClosed_tsupport η) (hs.trans ball_subset_closedBall)
    exact hc.smul_right

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
