import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatVolumeCharts

open Set Filter
open scoped Manifold Topology ContDiff

namespace ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource

/-- Extend a smooth test function by zero in chart coordinates.
The image of its support is compact and lies inside the chart target. -/
theorem compactTestInChart {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X] [CompactSpace X] [T2Space X]
    (x : X) (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (hs : tsupport f ⊆ (chartAt E x).source) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ (chartAt E x) '' tsupport f ∧
      ∀ z ∈ (chartAt E x).target, χ z = f ((chartAt E x).symm z) := by
  let c := chartAt E x
  let χ := c.target.indicator (f ∘ c.symm)
  have he (z : E) (hz : z ∈ c.target) : χ z = f (c.symm z) :=
    indicator_of_mem hz _
  have hk : IsCompact (c '' tsupport f) :=
    (isClosed_tsupport f).isCompact.image_of_continuousOn (c.continuousOn.mono hs)
  have ht : tsupport χ ⊆ c '' tsupport f := by
    apply closure_minimal _ hk.isClosed
    intro z hz
    have hz' : z ∈ c.target := by
      by_contra h
      exact hz (indicator_of_notMem h _)
    refine ⟨c.symm z, subset_tsupport f ?_, c.right_inv hz'⟩
    exact fun h => hz ((he z hz').trans h)
  refine ⟨χ,contDiff_iff_contDiffAt.mpr ?_,hk.of_isClosed_subset (isClosed_tsupport χ) ht,ht,he⟩
  intro z
  by_cases hz : z ∈ c.target
  · have hc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target := contMDiffOn_chart_symm
    have hd := (hf _).comp z (hc.contMDiffAt (c.open_target.mem_nhds hz))
    apply (contMDiffAt_iff_contDiffAt.mp hd).congr_of_eventuallyEq
    filter_upwards [c.open_target.mem_nhds hz] with y hy
    exact he y hy
  · have hn : z ∉ tsupport χ := by
      intro h
      obtain ⟨y,hy,rfl⟩ := ht h
      exact hz (c.map_source (hs hy))
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hn)

end ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
