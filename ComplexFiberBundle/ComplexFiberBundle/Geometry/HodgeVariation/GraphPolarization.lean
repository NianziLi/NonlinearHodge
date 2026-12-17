import ComplexFiberBundle.Geometry.HodgeVariation.GraphPairing
import ComplexFiberBundle.Geometry.HodgeVariation.GraphTwistedPoint
import ComplexFiberBundle.Geometry.HodgeVariation.FixedDeckColumns

/-!
Use one surface presentation and one flat real period matrix on a
neighborhood of each point. The bilinear relations on the actual fibers
supply a fixed real skew form giving a positive Hodge metric.
-/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TensorProduct
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
open LocalSheaf Flat Picard RelativeDifferential
open ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
open NonlinearHodge.PaperGeometry.PeriodCoordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    {hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f} {family : SmoothProjectiveCurves f}
    {k : ℕ}

open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
open NzLean.HolomorphicConnections.PolygonEdgePresentation
open ComplexFiberBundle.Geometry.PeriodMaps
open ComplexFiberBundle.Geometry.PeriodMaps.Automorphic
open scoped ComplexConjugate

namespace LocalGraph
variable (m : LocalGraph hf family k) (r : S) (hr : r ∈ m.dom)
    {W : Opens S} (s : W) (hs : s.val ∈ m.dom)


variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)



include surj dim hr in
theorem local_form (g : S → ℕ) (genus : ∀ t, HasGenus (CurveFiber f t) (g t)) :
    ∃ Q : RealForm k, (∀ x y, Q x y = -Q y x) ∧
      ∀ᶠ t in 𝓝 r, Polarized.Compatible Q (m.rePart t) (m.imPart t) := by
  let _ : ∀ t, LocallyPathConnectedSpace (CurveFiber f t) := Automorphic.localPath family
  obtain ⟨C,Γ,tc,a,h,sc,M,u,hu⟩ := m.fixed_deck hr (genus r)
  let e := CupPairing.edgeGen M
  have rel : ∀ᶠ t in 𝓝 r,
      (∀ x y, symplecticSum e (m.periodSum t u x) (m.periodSum t u y) = 0) ∧
      (∀ x, symplecticSum e (fun b => conj (m.periodSum t u x b)) (m.periodSum t u x) = 0 →
        x = 0) := by
    filter_upwards [m.dom.isOpen.eventually_mem hr,hu] with t ht hh
    obtain ⟨P,onto,H⟩ := hh ht
    obtain ⟨c,hc⟩ := Automorphic.fiberAtlas hf surj dim t
    let _ := c
    let _ := hc.1
    let _ : ConnectedSpace (CurveFiber f t) := (genus t).1
    let _ : CompactSpace (CurveFiber f t) := (CompactFamilyCharts.compact_regular family t).1
    exact m.bilinear_relations t ht P u H hc.2 M onto
  obtain ⟨Q,_,skew,hq⟩ := polarize_columns m.e u e m.rePart m.imPart
    (m.re_cont r hr) (m.im_cont r hr)
    (rel.mono fun _ h' => h'.1) rel.self_of_nhds.2
  exact ⟨Q,skew,hq⟩

include surj dim hr in
theorem polarized_chart (g : S → ℕ) (genus : ∀ t, HasGenus (CurveFiber f t) (g t)) :
    ∃ Q : RealForm k, (∀ x y, Q x y = -Q y x) ∧
      ∀ᶠ t in 𝓝 r, polarizedNear (m.chartPeriod t) (center E t) Q := by
  obtain ⟨Q,hQ,h⟩ := m.local_form r hr surj dim g genus
  refine ⟨Q,hQ,?_⟩
  filter_upwards [m.dom.isOpen.eventually_mem hr,eventually_eventually_nhds.mpr h] with t ht he
  exact m.chart_polarized t ht Q he
end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
