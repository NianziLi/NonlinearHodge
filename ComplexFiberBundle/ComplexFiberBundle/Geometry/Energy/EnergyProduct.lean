import ComplexFiberBundle.Geometry.Energy.GaugeEnergyCharts
import ComplexFiberBundle.Geometry.Energy.MarkedSemiharmonicEnergy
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

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
variable {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace Y] {n : ℕ} {g : GroupFrame G L n} {Q : Principal g j Y}
  {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}
  [T2Space X] [CompactSpace X]

namespace ProductVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Nonempty X] (F : Family E j) (C : HitchinConnection P D)

/-- The partial Fréchet derivative in isomonodromic product coordinates.
The parameter need not be a linear Beltrami slice. -/
theorem envelope_rate (M : Partition j) (u : E) :
    fderiv ℝ (envelope F C M) 0 u =
      4 * (phiMu Q (classOf (direction F u)) (Quot.mk _ (reference (centralPair Q P)))).re := by
  rw [(envelope_jet F C M).fderiv,trial_value F C M,infinitesimalEnergy_eq C M,
    productDifferential_horizontal,quarter_re,class_hamiltonian]

/-- On the product domain the harmonic reduction at each point can be
read independently. No derivative of this choice is used. -/
theorem physical_rate (M N : Partition j) (W : E → Point F C)
    (hW : ∀ᶠ y in 𝓝 (0:E), (W y).x = y) :
    HasFDerivAt (fun y => higgsNorm F C N (W y)) (fderiv ℝ (envelope F C M) 0) 0 ∧
    ∀ (u : E) (m : BeltramiRep j), classOf m = classOf (direction F u) →
      fderiv ℝ (fun y => higgsNorm F C N (W y)) 0 u = 2 * beltramiInner P N m ∧
      2 * beltramiInner P N m =
        4 * (phiMu Q (classOf m) (Quot.mk _ (reference (centralPair Q P)))).re := by
  have hd : HasFDerivAt (fun y => higgsNorm F C N (W y))
      (fderiv ℝ (envelope F C M) 0) 0 := by
    apply (envelope_jet F C M).differentiableAt.hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [hW] with y hy
    rw [physical_extension F C M N,hy]
  refine ⟨hd,?_⟩
  intro u m hm
  rw [hd.fderiv,envelope_rate,← hm]
  have hh := (principalVariation Q C M N m).2
  exact ⟨hh.symm,hh⟩

end ProductVariation
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
