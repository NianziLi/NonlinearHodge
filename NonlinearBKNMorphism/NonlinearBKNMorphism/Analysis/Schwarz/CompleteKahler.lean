import NonlinearBKNMorphism.Analysis.Schwarz.RawVariation
import NonlinearBKNMorphism.Analysis.Schwarz.RawMinimizer
import NonlinearBKNMorphism.Analysis.Schwarz.ChartAxisSpeed

/-!
# The Omori–Yau principle for a complete Kähler metric

The hypotheses are completeness of the Hermitian length metric,
closedness of the form and the same lower cotangent curvature bound
as in the relative Schwarz theorem. The proof uses variations of short
regular segments along an arbitrary metric minimizing segment.
-/

noncomputable section

open Filter Set ChartedSpace
open scoped Topology ContDiff Manifold

namespace NonlinearBKNMorphism.Schwarz

open ChernLu.Normal Bochner NonlinearHodge.PaperGeometry Sections

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℝ,B) ∞ S] [IsManifold 𝓘(ℂ,B) ∞ S]
    [T3Space S] [ConnectedSpace S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

theorem kahler_local_variation {μ : ℝ} (hd : Subfibrations.ClosedTwo Ω)
    (hb : cotangentBound Ω hΩ μ) :
    letI := hΩ.metricSpace (Subfibrations.continuous_complexJ B S)
    LocalVariation (VariationEnds Ω hΩ) (ricciTraceBound B μ) := by
  let _ := hΩ.metricSpace (Subfibrations.continuous_complexJ B S)
  intro p
  filter_upwards [raw_minimizers Ω hΩ p] with q hq
  intro a b D ha hab hb' hd₀ hd₁ he
  obtain ⟨⟨c,hc,hc',hc''⟩,⟨d,hd',hd'',hd'''⟩⟩ := hq.2 a b D hab he
  have hp := mem_chart_source B p
  exact ⟨raw_variation_step Ω hΩ p hb hd hp hq.1 ha hab hb' hd₀ hd₁ hc hc' hc'',
    raw_variation_step Ω hΩ p hb hd hq.1 hp ha hab hb' hd₀ hd₁ hd' hd'' hd'''⟩

/-- The squared distance admits upper supports along every unitary
axis with a uniform bound on their total second derivative. -/
theorem kahler_distance_trace (hc : hΩ.Complete (Subfibrations.continuous_complexJ B S))
    (hd : Subfibrations.ClosedTwo Ω) {μ : ℝ} (hb : cotangentBound Ω hΩ μ) :
    letI := hΩ.metricSpace (Subfibrations.continuous_complexJ B S)
    DistanceTraceBound (unitaryFrame Ω hΩ) (ricciTraceBound B μ) := by
  let _ := hΩ.metricSpace (Subfibrations.continuous_complexJ B S)
  exact distanceTrace_of_variation (unitaryFrame Ω hΩ) (hermitian_hopf_rinow hΩ (Subfibrations.continuous_complexJ B S) hc).2
    (kahler_local_variation Ω hΩ hd hb) (fun _ _ h => h.2.2.1 rfl)
    (variationEnds_one Ω hΩ)

/-- Remark 3.20. The lower bound on −iΛF of the cotangent bundle
implies the Omori–Yau condition for the given complete Kähler metric. -/
theorem omoriYau_of_complete_kahler (hc : hΩ.Complete (Subfibrations.continuous_complexJ B S))
    (hd : Subfibrations.ClosedTwo Ω) {μ : ℝ} (hb : cotangentBound Ω hΩ μ) :
    OmoriYau (unitaryFrame Ω hΩ) :=
  omoriYau_of_hermitian_trace Ω hΩ hc (kahler_distance_trace Ω hΩ hc hd hb)

end NonlinearBKNMorphism.Schwarz

