import ComplexFiberBundle.Geometry.HodgeVariation.GaugeSmoothLimit
import ComplexFiberBundle.Geometry.HodgeVariation.RapidGaugeSequence
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeCauchyRepresentatives
import ComplexFiberBundle.Geometry.HodgeVariation.AdjointGaugeReduction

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


/-- For arbitrary smooth form data, the adjoint gauge condition has a
smooth global solution. It need not be unique in the presence of a stabilizer. -/
theorem adjoint_equation [CompactSpace X] [T2Space X] : SmoothKernel.AdjointEquation P := by
  intro b p
  obtain ⟨s,hd,hv⟩ := rapid_gauge_sequence P b p
  obtain ⟨t,ht,hl⟩ := cauchy_representatives P s hd
  have hv' (u : Sec J) :
      Tendsto (fun n => gaugePair P (gaugeD P u) ((b,p) - gaugeD P (t n))) atTop (𝓝 0) := by
    simp_rw [ht]
    exact hv u
  apply GaugeSystem.glue_weak P b p t
  intro i
  obtain ⟨S,A,hs,ha⟩ := hl i
  exact ⟨S,A,hs,ha,GaugeSystem.isWeak_of_variations P i b p t S A hs ha hv'⟩

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end