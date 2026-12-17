import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicMetricBounds
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeDensity
import ComplexFiberBundle.Geometry.HodgeVariation.CurveDensityLocal
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

noncomputable section
open Complex LieAlgebra Filter MeasureTheory Set
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L}

variable [CompactSpace X] [T2Space X]

/-- Integrating a coordinate estimate over a single chart requires only
the nonnegativity and change of coordinates of the dominating density. -/
private theorem chart_l2_control {F : ι → ℂ → ℝ} (hF : IsDensity j F)
    (hn : ∀ i z, z ∈ (j.e i).target → 0 ≤ F i z)
    (i : ι) {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ (j.e i).target)
    {C : ℝ} (hC : 0 < C) {f : ℂ → ℂ} (hf : ContinuousOn f K)
    (h : ∀ z ∈ K, ‖f z‖ ^ 2 ≤ C * F i z) :
    lpNorm f 2 (volume.restrict K) ^ 2 ≤ C * chartIntegral j F := by
  have hl : lpNorm f 2 (volume.restrict K) = Real.sqrt (∫ z in K, ‖f z‖ ^ 2) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hf.aestronglyMeasurable_of_isCompact hK hK.measurableSet),Real.sqrt_eq_rpow]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,one_div]
  rw [hl,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
  have hcont : ContinuousOn (F i) K :=
    fun z hz => (hF.1 i z (hs hz)).continuousWithinAt
  calc
    _ ≤ ∫ z in K, C * F i z := by
      exact integral_mono_ae ((hf.norm.pow 2).integrableOn_compact hK)
        ((continuousOn_const.mul hcont).integrableOn_compact hK)
        ((ae_restrict_mem hK.measurableSet).mono h)
    _ = C * ∫ z in K, F i z := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_le_chartIntegral hF hn i hK hs) hC.le

theorem gaugeCoordinateNorm (P : HiggsData J) (i : ι) (K : Set ℂ)
    (hK : IsCompact K) (hs : K ⊆ (j.e i).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Bar J × Hol J, ∀ k,
      lpNorm (fun z => (Module.finBasis ℂ L).coord k (w.1.val i z)) 2
        (volume.restrict K) ^ 2 ≤ C * gaugePair P w w ∧
      lpNorm (fun z => (Module.finBasis ℂ L).coord k (w.2.val i z)) 2
        (volume.restrict K) ^ 2 ≤ C * gaugePair P w w := by
  obtain ⟨C,hC,h⟩ := fiber_metric_bound P i K hK hs
  refine ⟨C,hC,?_⟩
  intro w k
  have hF := gauge_isDensity P w w
  have hn := gaugeDensity_nonneg P w
  constructor
  · refine chart_l2_control hF hn i hK hs hC ?_ ?_
    · exact fun z hz => (w.1.property.2.1 i z (hs hz)
        ((Module.finBasis ℂ L).coord k)).continuousAt.continuousWithinAt
    intro z hz
    refine (h z hz _ k).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact le_add_of_nonneg_right (gaugeMetric_nonneg P i z (hs hz) (w.2.val i z))
  · refine chart_l2_control hF hn i hK hs hC ?_ ?_
    · exact fun z hz => (w.2.property.2.1 i z (hs hz)
        ((Module.finBasis ℂ L).coord k)).continuousAt.continuousWithinAt
    intro z hz
    refine (h z hz _ k).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact le_add_of_nonneg_left (gaugeMetric_nonneg P i z (hs hz) (w.1.val i z))

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
