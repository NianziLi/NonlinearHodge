import ComplexFiberBundle.Geometry.HodgeVariation.FamilyDeck
import ComplexFiberBundle.Geometry.HodgeVariation.GraphDeckPeriods

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TensorProduct
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.HolomorphicConnections.PolygonEdgePresentation
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open ComplexFiberBundle.Geometry.PeriodMaps
open ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
open NonlinearHodge.PaperGeometry.PeriodCoordinates
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
open LocalSheaf Flat Picard RelativeDifferential
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    {hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f} {family : SmoothProjectiveCurves f}
    {k g : ℕ} [T2Space X]
    (m : LocalGraph hf family k) {s : S} (hs : s ∈ m.dom)
    (hg : HasGenus (CurveFiber f s) g)

namespace LocalGraph

include hs hg in
/-- Transport one universal covering along the product chart. Its group action and
the real columns of its period map are independent of the parameter. -/
theorem fixed_deck :
    letI : ∀ t, LocallyPathConnectedSpace (CurveFiber f t) := Automorphic.localPath family
    ∃ (C Γ : Type) (_ : TopologicalSpace C) (_ : Group Γ) (_ : MulAction Γ C)
      (_ : SimplyConnectedSpace C) (_ : (FreeGroup (Letter g) ⧸ normalRelator g) ≃* Γ)
      (u : Fin (k+k) → Γ → ℝ), ∀ᶠ t in 𝓝 s, ∀ ht : t ∈ m.dom,
      ∃ (P : Automorphic.DeckCover (CurveFiber f t) C Γ) (_ : Function.Surjective P.p),
      ∀ v : holomorphic E (productsOfCurve family) t,
        P.period (specialization E (productsOfCurve family) t v) =
          ∑ j, entries (m.m.v t (m.sub ht) v) t j • (fun γ => (u j γ : ℂ)) := by
  let _ : ∀ t, LocallyPathConnectedSpace (CurveFiber f t) := Automorphic.localPath family
  obtain ⟨_,_,b,_⟩ := CompactFamilyCharts.smoothProjectiveFamilyChart family s
  obtain ⟨C,Γ,tc,a,h,sc,P,onto,⟨M⟩⟩ := Automorphic.familyDeck family hg
  obtain ⟨u,hu⟩ := m.deck_columns hs b P
  refine ⟨C,Γ,tc,a,h,sc,M,u,?_⟩
  filter_upwards [b.openSet.eventually_mem b.center,hu] with t hb ht
  intro h
  let e := IntegralFrame.homeo b t hb
  exact ⟨P.transport e,e.surjective.comp onto,ht h hb⟩

end LocalGraph
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
