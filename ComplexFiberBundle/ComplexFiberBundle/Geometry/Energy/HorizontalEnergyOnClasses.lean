import ComplexFiberBundle.Geometry.Energy.BeltramiBaseLinearity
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

namespace Mixed
open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open Horizontal
variable [T2Space X] [CompactSpace X]
  {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
  {n : ℕ} {g : GroupFrame G L n} {Q : Principal g j Y}

def realSlope (ξ : RealTangent j) (s : SolutionClass Q) : ℝ :=
  (functional ξ (onGauge Q s)).re

def horizontal10 (ξ : RealTangent j) (s : SolutionClass Q) : ℂ :=
  (1/2:ℂ) * ((realSlope ξ s : ℂ) - I * (realSlope (rotateBase ξ) s : ℂ))

omit [FiniteDimensional ℂ L] in
theorem realSlope_eq (ξ : RealTangent j) (s : SolutionClass Q) :
    realSlope ξ s = 4 * (phiMu Q ξ s).re :=
  quarter_re ξ (onGauge Q s)

omit [FiniteDimensional ℂ L] in
theorem horizontal10_eq (ξ : RealTangent j) (s : SolutionClass Q) :
    horizontal10 ξ s = 2 * phiMu Q ξ s := by
  rw [horizontal10,realSlope_eq,realSlope_eq,phi_rotate]
  generalize phiMu Q ξ s = a
  apply Complex.ext <;>
    norm_num [Complex.div_re,Complex.div_im,mul_re,mul_im] <;> ring

section Marked
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface

variable {p : X} {κ : Type*} {A : ParallelCover X p κ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  [ChartedSpace V G] [LieGroup 𝓘(ℂ,V) ∞ G]
  {K : CompactForm V G} {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}
  {C : HitchinConnection P D}


variable [ConnectedSpace X] {U : Transport X G} (B : Frames V A U (ofHitchin C))
    (R : ReducedSurface V A U K) (hj : CenterCompatible B R) (hl : InverseChartsSmooth B)

open GaugeEnergy
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison
open NonlinearHodge.PaperGeometry.ComplexConnections

variable (s : RightInverse (NonlinearHodge.PaperGeometry.ComplexConnections.projection
    (tangentProjection C))) (hs : MarkedSplitting B R s)

include hj hl hs in
theorem slope_at (ξ : RealTangent j) :
    energyD C (liftAt C s ξ) =
      realSlope ξ (Quot.mk _ (reference (centralPair Q P))) := by
  obtain ⟨m,hm⟩ : ∃ m : BeltramiRep j, classOf m = ξ :=
    Quot.inductionOn ξ (fun m => ⟨m,rfl⟩)
  obtain ⟨M⟩ := partition_exists j
  have h := ((energyFirstVariation C B R hj hl s hs).2.2.2 ξ).2.2 M m hm
  rw [realSlope_eq]
  exact h.1.trans h.2

include hj hl hs in
theorem complex_at (ξ : RealTangent j) :
    (1/2 : ℂ) * ((energyD C (liftAt C s ξ) : ℂ) -
      I * (energyD C (liftAt C s (rotateBase ξ)) : ℂ)) =
    2 * phiMu Q ξ (Quot.mk _ (reference (centralPair Q P))) := by
  rw [slope_at B R hj hl s hs,slope_at B R hj hl s hs]
  exact horizontal10_eq _ _

end Marked

end Mixed

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
