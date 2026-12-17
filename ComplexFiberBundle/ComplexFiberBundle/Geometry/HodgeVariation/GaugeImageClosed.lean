import ComplexFiberBundle.Geometry.HodgeVariation.EnergyGaugeLimit
import ComplexFiberBundle.Geometry.HodgeVariation.GaugePairLimit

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


/-- A smooth pair in the local L² closure of the smooth infinitesimal
gauge image on a compact curve belongs to this image. -/
theorem gauge_image_closed [CompactSpace X] [T2Space X]
    (s : ℕ → Sec J) (b : Bar J) (p : Hol J)
    (hb : ∀ i, ChartL2Limit (j.e i).target (fun n => (gaugeD P (s n)).1.val i) (b.val i))
    (hp : ∀ i, ChartL2Limit (j.e i).target (fun n => (gaugeD P (s n)).2.val i) (p.val i)) :
    ∃ u : Sec J, gaugeD P u = (b,p) :=
  gauge_limit_of_energy P s b p hb hp (gauge_pair_limit P s b p hb hp)

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end