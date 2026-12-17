import ComplexFiberBundle.Geometry.HodgeVariation.RankOneTwistedSimpson
import ComplexFiberBundle.Geometry.HodgeVariation.AutomorphicDescent

/-! The rank of the two Hodge blocks is the given topological genus. -/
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

open NzLean.HolomorphicConnections.FlatPrincipalDeckDescent
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open ComplexFiberBundle.Geometry.PeriodMaps
open ComplexFiberBundle.Geometry.PeriodMaps.Automorphic
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

theorem period_rank {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ,ℂ) ⊤ Y] [T2Space Y] [CompactSpace Y]
    {g : ℕ} (hg : HasGenus Y g) : Module.finrank ℂ (Periods Y) = 2*g := by
  let _ : ConnectedSpace Y := hg.1
  let _ : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace ℂ Y
  let _ : PathConnectedSpace Y := .of_locallyPathConnectedSpace
  let y := Classical.arbitrary Y
  obtain ⟨C,Γ,t,h,a,d,P,_,M,_,_,R,_⟩ := surfaceDeckAt hg y
  let J : FundamentalGroup Y y ≃* Γ := (orderCorrection y).trans (R.iso.symm.trans M)
  let L : TopOne Y →ₗ[ℂ] ↥(periodSpace (FundamentalGroup Y y)) :=
    { toFun z := ⟨fun g => P.period z (J g),by
        intro g h
        change P.period z (J (g * h)) = P.period z (J g) + P.period z (J h)
        rw [map_mul, P.period_mul]⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        funext g
        exact congrFun (map_add P.period v w) (J g)
      map_smul' := by
        intro c z
        apply Subtype.ext
        funext g
        exact congrFun (map_smul P.period c z) (J g) }
  have bij : Function.Bijective L := by
    constructor
    · intro v w e
      apply P.period_injective
      funext γ
      obtain ⟨g,rfl⟩ := J.surjective γ
      exact congrFun (congrArg Subtype.val e) g
    · intro z
      obtain ⟨v,hv⟩ := P.period_surjective (fun γ => z.val (J.symm γ))
        (fun a b => by rw [map_mul, z.property])
      refine ⟨v,Subtype.ext ?_⟩
      funext g
      change P.period v (J g) = z.val g
      simp only [hv,J.symm_apply_apply]
  let e := (CechPeriod.complexEquiv (chartedSpace_hasLocalContractions (X := Y))).trans
    (LinearEquiv.ofBijective L bij)
  exact e.finrank_eq.trans (periodRankOfGenus hg y)

namespace LocalGraph
variable (m : LocalGraph hf family k) (r : S) (hr : r ∈ m.dom)
    {W : Opens S} (s : W) (hs : s.val ∈ m.dom)


include hr in
theorem block_genus {g : ℕ} (hg : HasGenus (CurveFiber f r) g) : k = g := by
  let _ : ConnectedSpace (CurveFiber f r) := hg.1
  let P := family.localChart r
  let _ := FiberChart.hausdorff P
  let _ := FiberChart.compact P
  obtain ⟨c,hc⟩ := FiberChart.manifold P (family.compatible r r)
  let _ : IsManifold 𝓘(ℂ,ℂ) ⊤ (CurveFiber f r) := analyticCurveAtlas
  have e := (m.singularEquiv r hr).finrank_eq.trans (period_rank hg)
  change Module.finrank ℂ ((Fin k → ℂ) × (Fin k → ℂ)) = 2*g at e
  rw [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin] at e
  omega
end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
