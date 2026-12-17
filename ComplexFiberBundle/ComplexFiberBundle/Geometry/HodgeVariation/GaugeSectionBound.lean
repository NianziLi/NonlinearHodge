import ComplexFiberBundle.Geometry.HodgeVariation.RapidGaugeSequence
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeCauchyRepresentatives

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

/-- Local L² control on the energy unit ball, stated for sequences.
The vanishing of the stabilizer removes the ambiguity of the bounded
representatives supplied by the compactness argument. -/
theorem bounded_unit_sections [CompactSpace X] [T2Space X]
    (h : ∀ s : Sec J, gaugeD P s = 0 → s = 0)
    (s : ℕ → Sec J)
    (hs : ∀ n, gaugePair P (gaugeD P (s n)) (gaugeD P (s n)) ≤ 1) :
    ∀ i K, IsCompact K → K ⊆ (j.e i).target → ∀ l, ∃ C : ℝ, ∀ n,
      lpNorm (fun z => (Module.finBasis ℂ L).coord l ((s n).val i z))
        2 (volume.restrict K) ≤ C := by
  have hb (i : ι) (K : Set ℂ) (hK : IsCompact K) (hi : K ⊆ (j.e i).target) (l) :
      ∃ C : ℝ, ∀ n,
        lpNorm (fun z => (Module.finBasis ℂ L).coord l ((gaugeD P (s n)).1.val i z))
          2 (volume.restrict K) ≤ C ∧
        lpNorm (fun z => (Module.finBasis ℂ L).coord l ⁅higgsPart P i z,(s n).val i z⁆)
          2 (volume.restrict K) ≤ C := by
    obtain ⟨C,hC,hb⟩ := gaugeCoordinateNorm P i K hK hi
    refine ⟨Real.sqrt C,fun n => ?_⟩
    obtain ⟨ha,hb'⟩ := hb (gaugeD P (s n)) l
    have he := mul_le_mul_of_nonneg_left (hs n) hC.le
    rw [mul_one] at he
    simp only [← gaugeD_bracket]
    exact ⟨Real.le_sqrt_of_sq_le (ha.trans he), Real.le_sqrt_of_sq_le (hb'.trans he)⟩
  obtain ⟨t,ht,hb'⟩ := SmoothKernel.bounded_sections P s (fun n => (gaugeD P (s n)).1)
    (fun n => gaugeD_bar P (s n)) hb
  have eq : t = s := by
    funext n
    apply sub_eq_zero.mp
    apply h
    rw [map_sub,SmoothKernel.gauge_eq_of_test P _ _ (ht n),sub_self]
  exact eq ▸ hb'

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
