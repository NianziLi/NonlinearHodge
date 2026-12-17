import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

open Metric Filter
open scoped Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation

/-- Failure of eventual equicontinuity supplies a sequence of oscillating
maps whose parameters converge to the original parameter limit. -/
theorem select_disks {ι S : Type*} [MetricSpace S] {p : Filter ι} [p.NeBot]
    {a : ℂ} {f : ι → ℂ → S} {r δ : ℝ}
    {A : Type*} [MetricSpace A] {b : ι → A} {b₀ : A} (hb : Tendsto b p (𝓝 b₀))
    (hr : 0 < r) (hδ : 0 < δ)
    {P : ι → Prop} (hc : ∀ᶠ i in p, P i)
    (hbad : ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in p, ∀ z ∈ ball a ε, dist (f i z) (f i a) < δ) :
    ∃ idx : ℕ → ι, Tendsto (b ∘ idx) atTop (𝓝 b₀) ∧
      (∀ n, P (idx n)) ∧
      ∀ n, ∃ z ∈ closedBall a (r/2), δ ≤ dist (f (idx n) z) (f (idx n) a) ∧
        dist z a ≤ r / (16*((n:ℝ)+2)) := by
  have pick (n : ℕ) : ∃ i, dist (b i) b₀ < 1 / ((n:ℝ) + 1) ∧
      P i ∧
      ∃ z ∈ closedBall a (r/2), δ ≤ dist (f i z) (f i a) ∧
        dist z a ≤ r / (16*((n:ℝ)+2)) := by
    by_contra hh
    apply hbad
    refine ⟨min δ (min (r/2) (r / (16*((n:ℝ)+2)))), lt_min hδ (by positivity), ?_⟩
    filter_upwards [hc, Metric.tendsto_nhds.mp hb (1 / ((n:ℝ) + 1)) (by positivity)] with i hi hi'
    intro z hz
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp (lt_min_iff.mp (mem_ball.mp hz)).2
    exact lt_of_not_ge fun h => hh ⟨i,hi',hi,z,mem_closedBall.mpr h₁.le,h,h₂.le⟩
  choose idx hidx using pick
  refine ⟨idx,?_,fun n => (hidx n).2.1,fun n => (hidx n).2.2⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn
  exact (hidx n).1.trans hn

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
