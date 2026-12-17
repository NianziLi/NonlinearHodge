import ComplexFiberBundle.Geometry.HodgeVariation.RealLatticeProjection

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold ContDiff ComplexConjugate
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod
open DirectImage RealPeriod Cohomology

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
theorem fiber_local_contractions {S X : Type} [TopologicalSpace X] [TopologicalSpace S]
    {f : X → S} (family : SmoothProjectiveCurves f) (s : S) :
    HasLocalContractions (CurveFiber f s) := by
  obtain ⟨C,_⟩ := FiberChart.manifold (family.localChart s) (family.compatible s s)
  let _ := C
  exact chartedSpace_hasLocalContractions

theorem coordinate_local_contractions (X : Type) [TopologicalSpace X]
    [ChartedSpace (Coord 1) X] : HasLocalContractions X := by
  let h : ℂ ≃ₜ Coord 1 := (Homeomorph.piUnique (fun _ : Fin 1 => ℂ)).symm
  let _ : ChartedSpace ℂ (Coord 1) := h.chartedSpace
  let _ := ChartedSpace.comp ℂ (Coord 1) X
  exact chartedSpace_hasLocalContractions

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod
end
