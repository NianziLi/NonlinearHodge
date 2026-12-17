import ComplexFiberBundle.Geometry.HodgeVariation.SmoothSourceEquation
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeSourceBound

noncomputable section
open Complex LieAlgebra Filter Set MeasureTheory
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} (P : HiggsData J)


/-- On a compact curve without infinitesimal stabilizers, the linear
Higgs equation maps onto all smooth adjoint-valued mixed forms. -/
theorem smooth_surjection [CompactSpace X] [T2Space X]
    (h : ∀ s : Sec J, gaugeD P s = 0 → s = 0) (η : MixedForm J) :
    ∃ (b : Bar J) (p : Hol J), ∀ i z, z ∈ (j.e i).target →
      DbarAt (p.val i) z (⁅higgsPart P i z,b.val i z⁆ + η.val i z) :=
  solve_from_source P η (source_bound P h η)

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end