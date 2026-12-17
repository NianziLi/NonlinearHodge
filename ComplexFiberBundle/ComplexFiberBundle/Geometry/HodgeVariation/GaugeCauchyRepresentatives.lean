import ComplexFiberBundle.Geometry.HodgeVariation.BoundedAdjointSections
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeIncrements
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
noncomputable section
open Set Filter LieAlgebra MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J}



open SmoothKernel RotateSemiharmonicLift.HiggsData


/-- Replace a rapidly Cauchy gauge sequence by sections with exactly
the same two observations and local L² limits in every chart. -/
theorem cauchy_representatives [CompactSpace X] (P : HiggsData J) (s : ℕ → Sec J)
    (hd : ∀ i K, IsCompact K → K ⊆ (j.e i).target → ∀ r,
      ∃ C : ℝ, 0 < C ∧ ∀ n,
      lpNorm (fun z => (Module.finBasis ℂ L).coord r ((gaugeD P (s (n+1)-s n)).1.val i z))
        2 (volume.restrict K) ≤ C * ((1/2:ℝ)^n)^2 ∧
      lpNorm (fun z => (Module.finBasis ℂ L).coord r ((gaugeD P (s (n+1)-s n)).2.val i z))
        2 (volume.restrict K) ≤ C * ((1/2:ℝ)^n)^2) :
    ∃ t : ℕ → Sec J, (∀ n, gaugeD P (t n) = gaugeD P (s n)) ∧
      ∀ i, ∃ S A : ℂ → L, ChartL2Limit (j.e i).target (fun n => (t n).val i) S ∧
        ChartL2Limit (j.e i).target (fun n => (gaugeD P (t n)).1.val i) A := by
  obtain ⟨v,hv,hb⟩ := bounded_sections P (increments s)
    (fun n => (gaugeD P (increments s n)).1) (fun n => gaugeD_bar P (increments s n))
    (by
      intro i K hK hi r
      obtain ⟨C,hC,h⟩ := hd i K hK hi r
      exact ⟨C,gauge_increment_bounds P s i K ((Module.finBasis ℂ L).coord r) hC h⟩)
  exact integrated_limits P s v hd (fun n => gauge_eq_of_test P _ _ (hv n)) hb

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
