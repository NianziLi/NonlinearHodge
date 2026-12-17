import ComplexFiberBundle.Geometry.HodgeVariation.UniformSourceWindows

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

/-- A single gauge-energy constant works for all smooth mixed forms in a
sequence with locally uniformly bounded L² coordinates. -/
theorem uniform_source_bound [CompactSpace X] [T2Space X]
    (h : ∀ s : Sec J, gaugeD P s = 0 → s = 0)
    (η : ℕ → MixedForm J)
    (hη : ∀ i K, IsCompact K → K ⊆ (j.e i).target → ∀ l : L →ₗ[ℂ] ℂ,
      ∃ C : ℝ, ∀ n, lpNorm (fun z => l ((η n).val i z)) 2 (volume.restrict K) ≤ C) :
    ∃ C : ℝ, ∀ n (s : Sec J), (sourceTerm P (η n) s)^2 ≤
      C * gaugePair P (gaugeD P s) (gaugeD P s) := by
  by_contra hn
  push Not at hn
  have B := gaugePair_positive P
  have hu (n : ℕ) : ∃ k, ∃ s : Sec J, gaugePair P (gaugeD P s) (gaugeD P s) ≤ 1 ∧
      sourceTerm P (η k) s = (n:ℝ) := by
    obtain ⟨k,s,hs⟩ := hn ((n:ℝ)^2)
    let f := sourceTerm P (η k) s
    have hpos : 0 < f^2 := lt_of_le_of_lt
      (mul_nonneg (sq_nonneg _) (B.nonneg _)) hs
    have hf : f ≠ 0 := fun he => by rw [he] at hpos; norm_num at hpos
    refine ⟨k,((((n:ℝ) / f) : ℝ) : ℂ) • s,?_,?_⟩
    · rw [map_smul,B.smul,B.symm,B.smul]
      calc
        _ = ((n:ℝ)^2 * gaugePair P (gaugeD P s) (gaugeD P s)) / f^2 := by ring
        _ ≤ 1 := (div_le_one hpos).mpr hs.le
    · rw [sourceTerm_real]
      exact div_mul_cancel₀ _ hf
  choose k s hs hsrc using hu
  obtain ⟨C,hC⟩ := uniform_source_on_unit_sequences P h (η ∘ k) (by
    intro i K hK hi l
    obtain ⟨B,hB⟩ := hη i K hK hi l
    exact ⟨B,fun n => hB (k n)⟩) s hs
  obtain ⟨n,hn⟩ := exists_nat_gt C
  exact hn.not_ge ((hsrc n).symm.trans_le (hC n))

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
