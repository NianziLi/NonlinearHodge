import ComplexFiberBundle.Geometry.HodgeVariation.GaugeSourceWindows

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

/-- The source functional is continuous in the gauge energy whenever the
infinitesimal gauge operator has trivial kernel. -/
theorem source_bound [CompactSpace X] [T2Space X]
    (h : ∀ s : Sec J, gaugeD P s = 0 → s = 0)
    (η : MixedForm J) :
    ∃ C : ℝ, ∀ s : Sec J, (sourceTerm P η s)^2 ≤
      C * gaugePair P (gaugeD P s) (gaugeD P s) := by
  by_contra hn
  push Not at hn
  have B := gaugePair_positive P
  have hu (n : ℕ) : ∃ s : Sec J, gaugePair P (gaugeD P s) (gaugeD P s) ≤ 1 ∧
      sourceTerm P η s = (n:ℝ) := by
    obtain ⟨s,hs⟩ := hn ((n:ℝ)^2)
    let f := sourceTerm P η s
    have hpos : 0 < f^2 := lt_of_le_of_lt
      (mul_nonneg (sq_nonneg _) (B.nonneg _)) hs
    have hf : f ≠ 0 := fun he => by rw [he] at hpos; norm_num at hpos
    refine ⟨((((n:ℝ) / f) : ℝ) : ℂ) • s,?_,?_⟩
    · rw [map_smul,B.smul,B.symm,B.smul]
      calc
        _ = ((n:ℝ)^2 * gaugePair P (gaugeD P s) (gaugeD P s)) / f^2 := by ring
        _ ≤ 1 := (div_le_one hpos).mpr hs.le
    · rw [sourceTerm_real]
      exact div_mul_cancel₀ _ hf
  choose s hs hsrc using hu
  obtain ⟨C,hC⟩ := source_bounded_on_unit_sequences P h η s hs
  obtain ⟨n,hn⟩ := exists_nat_gt C
  exact hn.not_ge ((hsrc n).symm.trans_le (hC n))

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
