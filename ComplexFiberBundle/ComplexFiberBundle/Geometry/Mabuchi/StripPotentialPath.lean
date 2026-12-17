import ComplexFiberBundle.Geometry.Mabuchi.StripGlobalApproximation
import ComplexFiberBundle.Geometry.Mabuchi.StripPositiveApproximation
import ComplexFiberBundle.Geometry.Mabuchi.StripTimeExtension
import ComplexFiberBundle.Geometry.Mabuchi.BBTestRegular

noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {U : ℝ → Y → ℝ} {V W : ℕ → ℝ → Y → ℝ}

theorem StripApproximation.time_germ (h : StripApproximation Ω U V)
    (he : ∀ j t, t ∈ Icc (0:ℝ) 1 → W j =ᶠ[𝓝 t] V j) :
    StripApproximation Ω U W := by
  have hg (j) (c : Patch n Y) (p : StripPoint n) (hp : p.1 ∈ Icc (0:ℝ) 1) :
      localPath c (W j) =ᶠ[𝓝 p] localPath c (V j) := by
    filter_upwards [(continuousAt_fst (p := p)).eventually (he j p.1 hp)] with q hq
    exact congrFun hq (c.param q.2)
  refine ⟨fun j c p hp => (h.smooth j c p hp).congr_of_eventuallyEq (hg j c p hp.1),?_,?_⟩
  · intro j c p hp r s w hn
    rw [(hg j c p hp.1).fderiv.fderiv_eq]
    exact h.strict j c p hp r s w hn
  intro c K hK hc
  exact (h.compact c K hK hc).congr_on (fun _ _ => EventuallyEq.rfl)
    (fun j p hp => (hg j c p hp.1).symm)

variable [BorelSpace Y] [CompactSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

theorem StripApproximation.potential_path (h : StripApproximation Ω U V)
    (hΩ : Kahler Ω) (hs : ∀ j (c : Patch n Y) (p : StripPoint n), p.2 ∈ c.dom →
      ContDiffAt ℝ ∞ (localPath c (V j)) p) :
    ∃ (W : ℕ → ℝ → Y → ℝ) (ρ : ℕ → ℝ → Forms n Y),
      (∀ j, BB.PotentialPath Ω (ρ j) (W j)) ∧ StripApproximation Ω U W := by
  choose W ρ hW hp hr he hg using h.extend_time hΩ hs
  exact ⟨W,ρ,fun j => ⟨hΩ,hW j,hp j,hr j,he j⟩,h.time_germ hg⟩

variable [T2Space Y]

theorem strict_strip_of_local (hΩ : Kahler Ω)
    (h : ∀ (d : Patch n Y) (x : Coord n) (r : ℝ), 0 < r → closedBall x r ⊆ d.dom →
      let f := localPath d U
      let D := ball x (r/2)
      (∀ p ∈ Icc (0:ℝ) 1 ×ˢ D, HasFDerivWithinAt f (stripD f p)
        (Icc (0:ℝ) 1 ×ˢ (univ : Set (Coord n))) p) ∧
      (∀ t, endTime t → ∀ z ∈ D, ContDiffAt ℝ ∞ (fun w => f (t,w)) z) ∧
      ∃ F, (∀ j, ContDiff ℝ ∞ (F j)) ∧ LocalApproximation (Ω d) f D F) :
    ∃ W : ℕ → ℝ → Y → ℝ, (∀ j (c : Patch n Y) (p : StripPoint n), p.2 ∈ c.dom →
      ContDiffAt ℝ ∞ (localPath c (W j)) p) ∧ StripApproximation Ω U W := by
  obtain ⟨V,hs,ha⟩ := StripSum.local_to_global hΩ h
  exact strictize_approximation hΩ hs ha

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
