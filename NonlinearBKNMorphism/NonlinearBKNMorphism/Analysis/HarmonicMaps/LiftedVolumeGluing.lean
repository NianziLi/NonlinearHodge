import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatVolumeCharts

noncomputable section
open MeasureTheory TopologicalSpace Set
open scoped Manifold ContDiff ENNReal

namespace ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
open HeatFlow.Parabolic Hadamard CompactRealFormMetricDescent

/-- Glue compatible chart measures along a countable disjoint Borel refinement. -/
theorem glueChartMeasures (E : Type*) [TopologicalSpace E] {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [ChartedSpace E X] (V : X → Measure X)
    (agree : ∀ x y : X, ∀ W : Set X, MeasurableSet W →
      W ⊆ (chartAt E x).source ∩ (chartAt E y).source → V x W = V y W) :
    ∃ σ : Measure X, ∀ x : X, ∀ W : Set X, MeasurableSet W →
      W ⊆ (chartAt E x).source → σ W = V x W := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0,fun x => (hX.false x).elim⟩
  obtain ⟨x₀⟩ := hX
  obtain ⟨s,hs,hcover⟩ := TopologicalSpace.countable_cover_nhds
    (fun x : X => chart_source_mem_nhds E x)
  have hx₀ : x₀ ∈ ⋃ x ∈ s, (chartAt E x).source := by rw [hcover]; trivial
  obtain ⟨x,hx,_⟩ := mem_iUnion₂.mp hx₀
  obtain ⟨f,rfl⟩ := hs.exists_eq_range ⟨x,hx⟩
  let U (i : ℕ) := (chartAt E (f i)).source
  have hU : (⋃ i, U i) = univ := by simpa only [biUnion_range] using hcover
  have hB : ∀ i, MeasurableSet (disjointed U i) :=
    MeasurableSet.disjointed (fun i => (chartAt E (f i)).open_source.measurableSet)
  have partition (μ : Measure X) :
      Measure.sum (fun i => μ.restrict (disjointed U i)) = μ := by
    rw [← Measure.restrict_iUnion (disjoint_disjointed _) hB, iUnion_disjointed,
      hU, Measure.restrict_univ]
  refine ⟨Measure.sum (fun i => (V (f i)).restrict (disjointed U i)), ?_⟩
  intro a W hm hw
  apply Eq.trans _ (congrArg (fun μ : Measure X => μ W) (partition (V a)))
  rw [Measure.sum_apply _ hm, Measure.sum_apply _ hm]
  apply tsum_congr
  intro i
  rw [Measure.restrict_apply hm,Measure.restrict_apply hm]
  exact agree (f i) a _ (hm.inter (hB i))
    (fun _ h => ⟨disjointed_subset U i h.2,hw h.1⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

/-- The chart density integrated over the part of a Borel set seen by the chart. -/
def chartMass (g : X → Bil E) (x : X) (W : Set X) : ℝ≥0∞ :=
  ∫⁻ z in (chartAt E x).target ∩ (chartAt E x).symm ⁻¹' W,
    ENNReal.ofReal (chartVolumeDensity (metricInChart g x z))
      ∂(Module.finBasis ℝ E).addHaar

def localVolume (g : X → Bil E) (x : X) : Measure X :=
  let c := chartAt E x
  let μ := (Module.finBasis ℝ E).addHaar
  ((μ.restrict c.target).withDensity (fun z =>
    ENNReal.ofReal (chartVolumeDensity (metricInChart g x z)))).map c.symm

theorem localVolume_apply (g : X → Bil E) (x : X) {W : Set X} (hW : MeasurableSet W) :
    localVolume g x W = chartMass g x W := by
  let c := chartAt E x
  let μ := (Module.finBasis ℝ E).addHaar
  have ht : MeasurableSet c.target := c.open_target.measurableSet
  have hm : AEMeasurable c.symm (μ.restrict c.target) :=
    c.continuousOn_symm.aemeasurable ht
  unfold localVolume chartMass
  rw [Measure.map_apply_of_aemeasurable (hm.mono_ac (withDensity_absolutelyContinuous _ _)) hW,
    ← restrict_withDensity ht, Measure.restrict_apply' ht, withDensity_apply', inter_comm]

/-- The overlap identity for the Riemannian densities gives a global volume measure. -/
theorem existsVolume [SecondCountableTopology X] (g : X → Bil E)
    (agree : ∀ x y : X, ∀ W : Set X, MeasurableSet W →
      W ⊆ (chartAt E x).source ∩ (chartAt E y).source → chartMass g x W = chartMass g y W) :
    ∃ σ : Measure X, IsRiemannianVolume σ g := by
  have h (x y : X) (W : Set X) (hm : MeasurableSet W)
      (hw : W ⊆ (chartAt E x).source ∩ (chartAt E y).source) :
      localVolume g x W = localVolume g y W := by
    rw [localVolume_apply g x hm,localVolume_apply g y hm]
    exact agree x y W hm hw
  obtain ⟨σ,hs⟩ := glueChartMeasures E (localVolume g) h
  exact ⟨σ,fun x W hm hw => (hs x W hm hw).trans (localVolume_apply g x hm)⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
end
