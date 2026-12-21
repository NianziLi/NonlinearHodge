import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HarmonicGramEquation

noncomputable section

open Filter Set NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open NzLean.NonlinearHarmonicMetrics.Definition515
namespace ComplexFiberBundle.Geometry.HarmonicMetrics

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u

theorem smooth_representative (S G : ComplexManifold.{u})
    [NormedSpace ℝ S.model] [FiniteDimensional ℝ S.model] [IsManifold 𝓘(ℝ,S.model) ∞ S.carrier]
    [NormedSpace ℝ G.model] [Group G.carrier]
    {K : Subgroup G.carrier} {D : Type u} [TopologicalSpace D] {π : D → S.carrier}
    (hc : IsCoveringMap π) {om g : S.carrier → Bil S.model}
    (hg : IsSmoothRiemannianMetric S.model g)
    (he : ∀ d u v, g d u v = om d u (Complex.I • v))
    {f : D → G.carrier ⧸ K} (hf : harmonicOnQuotient S G π om K f)
    {p : S.carrier} {x : S.model} (hx : x ∈ (chartAt S.model p).target)
    {τ : S.model → D}
    (ht : ∀ᶠ z in 𝓝 x, ContinuousAt τ z ∧ π (τ z) = (chartAt S.model p).symm z) :
    ∃ a : S.model → G.carrier,
      (∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ a z) ∧
      ∀ᶠ z in 𝓝 x, (QuotientGroup.mk (a z) : G.carrier ⧸ K) = f (τ z) := by
  obtain ⟨k,cc,m,hm,hv⟩ := hf
  let W := Fin k → ℝ
  let Q := G.carrier ⧸ K
  let _ : ChartedSpace W Q := cc
  obtain ⟨_,_,hmf,_,hs,hsym,hpos,hsm,_,_⟩ := hm
  let _ : IsManifold 𝓘(ℝ,W) ∞ Q := hmf
  have hr : IsSmoothRiemannianMetric W m := by
    refine ⟨hsym,hpos,?_⟩
    intro q _ v w
    exact hsm q _ ((chartAt W q).map_source (mem_chart_source _ _)) v w
  obtain ⟨r,hsr⟩ := hs (f (τ x))
  have hcont : ContinuousAt (f ∘ τ) x := hv.1.continuousAt.comp ht.self_of_nhds.1
  have hsec := hcont.eventually hsr
  refine ⟨r ∘ f ∘ τ,?_,hsec.mono fun _ h => h.1⟩
  filter_upwards [hsec,ht.eventually_nhds,(chartAt S.model p).open_target.mem_nhds hx]
    with y hy ht' hy'
  have htr := harmonic_sheet_trace S hc hg he hr hv hy' ht'
  have hyc : ContinuousAt (f ∘ τ) y := hv.1.continuousAt.comp ht'.self_of_nhds.1
  have hyf : ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,W) ∞ (f ∘ τ) y := by
    refine contMDiffAt_iff_target.mpr ⟨hyc,?_⟩
    exact htr.1.contMDiffAt
  exact hy.2.comp y hyf

end ComplexFiberBundle.Geometry.HarmonicMetrics
