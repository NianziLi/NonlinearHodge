import ComplexFiberBundle.Geometry.Energy.GaugeEnergyCharts
import ComplexFiberBundle.Geometry.Energy.HorizontalEnergyComparison
import ComplexFiberBundle.Geometry.HodgeVariation.JointModuliDolbeaultDifference

noncomputable section
open Complex LieAlgebra Filter MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

namespace GaugeEnergy
open Horizontal
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison
open NonlinearHodge.PaperGeometry.ComplexConnections
open NzLean.VariationNonabelianHodgeStructure.LiftComparison
open NzLean.VariationNonabelianHodgeStructure.JointLiftRotationCriterion
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface

variable {p : X} {κ : Type*} {A : ParallelCover X p κ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace V G] [LieGroup 𝓘(ℂ,V) ∞ G]
  {K : CompactForm V G}


open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
variable [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- The real restriction of the marked connection supplies the horizontal
semiharmonic vector at every base class. Use the projection of that
vector to match the two choices of Beltrami coordinates. -/
theorem markedSemiharmonicEnergy {Z : Type*} [TopologicalSpace Z] {n : ℕ} {g : GroupFrame G L n}
    (Q : Principal g j Z) {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}
    (C : HitchinConnection P D) {U : Transport X G} (B : Frames V A U (ofHitchin C))
    (R : ReducedSurface V A U K) (hj : CenterCompatible B R) (hl : InverseChartsSmooth B)
    (s : RightInverse (NonlinearHodge.PaperGeometry.ComplexConnections.projection (tangentProjection C))) (hs : MarkedSplitting B R s)
    (ξ : RealTangent j) :
    ∃ u : SemiharmonicTangent C,
      s.val (realVector (baseEquiv j ξ)) = realVector u ∧
      (∃ ν, IsomonodromicLift B ν u ∧ markedBaseMap B R hj hl ν = ξ) ∧
      ∀ (M : Partition j) (m : BeltramiRep j), classOf m = ξ →
        normDifferential C u = 2 * beltramiInner P M m ∧
        2 * beltramiInner P M m = 4 * (phiMu Q ξ (Quot.mk _ (reference (centralPair Q P)))).re := by
  obtain ⟨u,ν,hu,hm⟩ := hs (baseEquiv j ξ)
  have he : markedBaseMap B R hj hl ν = ξ := by
    apply (baseEquiv j).injective
    rw [← horizontal_base B hj hl ν u hm,← tangentProjection_comparison]
    exact real_projection s hu
  refine ⟨u,hu,⟨ν,hm,he⟩,?_⟩
  intro M m h
  obtain ⟨_,_,_,_,_,_,hform⟩ := compareHorizontalEnergy Q C B R hj hl ν
  obtain ⟨_,hq,hx⟩ := hform M m (h.trans he.symm)
  rw [he] at hq
  exact ⟨hx u hm,hq⟩

/-- The marked horizontal derivative on the quotient and its value
in every finite-gauge family reading that vector. -/
theorem markedGaugeDifferential {Z : Type*} [TopologicalSpace Z] {n : ℕ} {g : GroupFrame G L n}
    (Q : Principal g j Z) {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}
    (C : HitchinConnection P D) {U : Transport X G} (B : Frames V A U (ofHitchin C))
    (R : ReducedSurface V A U K) (hj : CenterCompatible B R) (hl : InverseChartsSmooth B)
    (s : RightInverse (NonlinearHodge.PaperGeometry.ComplexConnections.projection
      (tangentProjection C))) (hs : MarkedSplitting B R s)
    (ξ : RealTangent j) :
    ∃ u : SemiharmonicTangent C,
      s.val (realVector (baseEquiv j ξ)) = realVector u ∧
      (∃ ν, IsomonodromicLift B ν u ∧ markedBaseMap B R hj hl ν = ξ) ∧
      RestrictionDerivative C (energyD C) ∧
      (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
        (q : E → Solution P) (W : FamilyOfPairs P E),
        (∀ᶠ y in 𝓝 (0:E), (q y).val = GaugeEnergy.projection W y) →
        q 0 = centralSolution C ∧ DifferentiableAt ℝ (energy P ∘ q) 0 ∧
        ∀ v w, Tangent W v w → tangentClass C w = u →
          fderiv ℝ (energy P ∘ q) 0 v = energyD C u) ∧
      ∀ (M : Partition j) (m : BeltramiRep j), classOf m = ξ →
        energyD C u = 2 * beltramiInner P M m ∧
        2 * beltramiInner P M m = 4 * (phiMu Q ξ (Quot.mk _ (reference (centralPair Q P)))).re := by
  obtain ⟨u,hu,hν,hE⟩ := markedSemiharmonicEnergy Q C B R hj hl s hs ξ
  refine ⟨u,hu,hν,energyD_spec C,?_,?_⟩
  · intro E _ _ q W h
    obtain ⟨hq,hd,hv⟩ := field_chart C q W h
    refine ⟨hq,hd,?_⟩
    intro v w hw he
    rw [hv v w hw,he]
  · rw [energyD_eq]
    exact hE

end GaugeEnergy

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
