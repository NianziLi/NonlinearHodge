import ComplexFiberBundle.Geometry.Energy.ReductionEnvelope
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

namespace Dirichlet
open BeltramiEnergy Set

namespace Reduction
open Evolution
open ComplexFiberBundle.Geometry.HodgeVariation.CompactReductionLog
variable {R : HiggsData J}

variable [CompactSpace X] [T2Space X]

theorem along [Nonempty X] (C : HitchinConnection P D) (M : Partition j)
    (m : BeltramiRep j) :
    HasDerivAt (infimum C M m)
      (infinitesimalEnergy C (baseEquiv j (classOf m),0)) 0 := by
  have hu := trial_energy C M m 0
  rw [map_zero] at hu
  refine squeezed (leastEnergy_deriv C M m) hu ?_ ?_
  · rw [leastEnergy_zero C,FixedEnergy.at_zero]
  · filter_upwards [admissible_near m] with t ht
    exact ⟨least_le C M ht,(estimates C M ht).2⟩

open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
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



/-- No representative lift or family of solutions is required. Each
marked isomonodromic tangent has a canonical reading in the infinitesimal
product, and the actual Dirichlet infimum has the stated derivative. -/
theorem markedVariation [ConnectedSpace X] {U : Transport X G}
    (B : Frames V A U (ofHitchin C))
    (R : ReducedSurface V A U K) (hj : CenterCompatible B R) (hl : InverseChartsSmooth B)
    (ν : TeichTangent R.surface) :
    let ξ := markedBaseMap B R hj hl ν
    let y : BaseTangent j × FlatQuotient P := (baseEquiv j ξ,0)
    Reads B R hj hl (R.lift ν) y ∧ (∀ u, Reads B R hj hl (R.lift ν) u → u = y) ∧
    ∀ (M N : Partition j) (m : BeltramiRep j), classOf m = ξ →
      IsMinOn (value C M m 0) univ (origin P) ∧
      infimum C M m 0 = 2 * M.integral (fun i z => normCross P (center P) (center P) i z) ∧
      HasDerivAt (infimum C M m) (infinitesimalEnergy C y) 0 ∧
      infinitesimalEnergy C y = 2 * beltramiInner P N m ∧
      2 * beltramiInner P N m = 4 * (quarterIntegral ξ (higgsSquare P)).re := by
  obtain ⟨hr,hu,hv,_⟩ := firstVariationOnMarkedTangents B R hj hl ν
  refine ⟨hr,hu,?_⟩
  intro M N m hm
  refine ⟨minimum C M m,?_,?_,(hv M N m hm).2⟩
  · rw [infimum_origin C,FixedEnergy.at_zero]
  · have hd := along C M m
    rw [hm] at hd
    exact hd

theorem principalVariation [Nonempty X] {G₀ Y : Type*} [TopologicalSpace G₀] [Group G₀]
    [IsTopologicalGroup G₀] [TopologicalSpace Y] {n : ℕ} {g : GroupFrame G₀ L n}
    (Q : Principal g j Y) {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}
    (C : HitchinConnection P D) (M N : Partition j) (m : BeltramiRep j) :
    HasDerivAt (infimum C M m) (2 * beltramiInner P N m) 0 ∧
      2 * beltramiInner P N m =
      4 * (phiMu Q (classOf m) (Quot.mk _ (reference (centralPair Q P)))).re := by
  have h : 2 * beltramiInner P N m = (functional (classOf m) (higgsSquare P)).re := by
    rw [inner_eq]
    ring
  constructor
  · have he := along C M m
    rw [infinitesimalEnergy_eq C M,productDifferential_horizontal,← h] at he
    exact he
  · rw [h,quarter_re,class_hamiltonian Q P]

end Reduction
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
