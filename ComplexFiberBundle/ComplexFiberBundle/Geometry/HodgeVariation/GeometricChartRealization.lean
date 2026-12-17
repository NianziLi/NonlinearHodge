import ComplexFiberBundle.Geometry.HodgeVariation.GeometricManifoldCoordinates

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
universe u v w
variable {X : Type u} [TopologicalSpace X] {Y : Type v}
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {forget : X → Y} {r : Plots Y} {x y : X}

/-- An assignment of honest geometric chart centers with a fixed
model on the locus under consideration. -/
structure Realization (forget : X → Y) (r : Plots Y)
    (E : Type w) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  stable : ParamStable r
  atPoint : ∀ x, Center forget r E x

namespace Realization
variable (A : Realization forget r E)

abbrev charts : ChartedSpace E X where
  atlas := range fun x => (A.atPoint x).coord
  chartAt x := (A.atPoint x).coord
  mem_chart_source x := (A.atPoint x).mem
  chart_mem_atlas x := ⟨x,rfl⟩

theorem manifold [FiniteDimensional ℂ E] :
    letI := A.charts
    IsManifold 𝓘(ℂ,E) ω X := by
  let _ := A.charts
  let _ := FiniteDimensional.completeSpace ℂ E
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ range (fun x => (A.atPoint x).coord) at he
  change e' ∈ range (fun x => (A.atPoint x).coord) at he'
  obtain ⟨x,rfl⟩ := he
  obtain ⟨y,rfl⟩ := he'
  let t := (A.atPoint x).coord.symm.trans (A.atPoint y).coord
  have hd : DifferentiableOn ℂ t t.source := fun _ h =>
    ((A.atPoint x).compatible (A.atPoint y) A.stable h).differentiableWithinAt
  have hc : ContDiffOn ℂ ω t t.source := (MultiComplexRegularity.differentiableOn_analyticOnNhd t.open_source hd).contDiffOn
    t.open_source.uniqueDiffOn
  simpa only [mfld_simps,t] using! hc

/-- Restriction of a realized quotient to a genuine complex-manifold
object when the topological separation and countability hold. -/
def object {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [T2Space X] [SecondCountableTopology X]
    (A : Realization forget r E) : ComplexManifold.{u} where
  carrier := X
  model := E
  charted := A.charts
  smoothAtlas := by
    let _ := A.charts
    exact A.manifold.of_le le_top

end Realization
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end