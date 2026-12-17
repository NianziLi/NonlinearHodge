import ComplexFiberBundle.Geometry.Energy.HiggsNormAtLift
import Mathlib.Analysis.SpecialFunctions.Exponential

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

namespace Horizontal
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface

variable {p : X} {κ : Type*} {A : ParallelCover X p κ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace V G] [LieGroup 𝓘(ℂ,V) ∞ G]
  {K : CompactForm V G} {C : HitchinConnection P D}


open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
variable [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- The computation is unchanged on a genuine solution germ whose
marked character is stationary to first order. -/
theorem actual_germ [IsSemisimple ℂ L] {F : ℝ → Transport X G}
    (B : Frames V A (F 0) (ofHitchin C)) (W : HiggsCurve V A F)
    {R : ReducedSurface V A (F 0) K} (H : MetricJet.Germ P)
    (hc : W.HitchinThrough R) (h : Describes B W H)
    (hj : CenterCompatible B R) (hl : InverseChartsSmooth B)
    (ν : TeichTangent R.surface) (hv : jointProjection W hc = R.lift ν) (M : Partition j) :
    HasDerivAt (HitchinFirstVariation.energy B W M) (horizontalDerivative B R hj hl ν) 0 := by
  obtain ⟨u,⟨hr,hd⟩,_⟩ := solution_energy B W H hc h hj hl M
  rw [hv] at hr
  rw [reads_unique B R hj hl hr (reads_horizontal B R hj hl ν)] at hd
  rw [horizontal_eq]
  exact hd

variable {U : Transport X G} (B : Frames V A U (ofHitchin C))
  (R : ReducedSurface V A U K) (hj : CenterCompatible B R) (hl : InverseChartsSmooth B)
  (ν : TeichTangent R.surface)

theorem adjoint_formula (M : Partition j) (m : BeltramiRep j)
    (hm : classOf m = markedBaseMap B R hj hl ν) :
    horizontalDerivative B R hj hl ν = 2 * beltramiInner P M m ∧
    2 * beltramiInner P M m =
      4 * (quarterIntegral (markedBaseMap B R hj hl ν) (higgsSquare P)).re := by
  rw [horizontal_eq]
  exact ((firstVariationOnMarkedTangents B R hj hl ν).2.2.1 M M m hm).2

theorem full_tangent_formula (x : SemiharmonicTangent C)
    (hx : IsomonodromicLift B ν x) (M : Partition j) (m : BeltramiRep j)
    (hm : classOf m = markedBaseMap B R hj hl ν) :
    normDifferential C x = 2 * beltramiInner P M m ∧
    2 * beltramiInner P M m =
      4 * (quarterIntegral (markedBaseMap B R hj hl ν) (higgsSquare P)).re := by
  rw [horizontal_norm B R hj hl ν x hx]
  exact adjoint_formula B R hj hl ν M m hm

end Horizontal

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
