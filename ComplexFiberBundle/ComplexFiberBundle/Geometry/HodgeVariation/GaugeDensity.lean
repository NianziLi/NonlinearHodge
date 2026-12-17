import ComplexFiberBundle.Geometry.HodgeVariation.GaugeDifferential
import ComplexFiberBundle.Geometry.HodgeVariation.CurveDensity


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

theorem gaugeDag_smul (i : ι) (z a : ℂ) (v : L) :
    P.dag i z (a • v) = conj a • P.dag i z v := by
  simp only [HiggsData.dag,map_smulₛₗ]

theorem gaugeMetric_cont (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    {r : ℂ → ℂ} (b c : forms J r) :
    ContinuousAt (fun w => P.reduction.pair (b.val i w) (P.dag i w (c.val i w))) z := by
  let u := b.val i
  let v := c.val i
  change ContinuousAt (fun w => P.reduction.pair (u w) (P.dag i w (v w))) z
  let e := Module.finBasis ℂ L
  have h (w : ℂ) : P.reduction.pair (u w) (P.dag i w (v w)) =
      ∑ k, e.coord k (u w) * P.reduction.pair (e k) (P.dag i w (v w)) := by
    conv_lhs => rw [← e.sum_repr (u w)]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
      smul_eq_mul,Module.Basis.coord_apply]
  simp_rw [h]
  apply ContDiffAt.continuousAt (n := ∞) (𝕜 := ℝ)
  apply ContDiffAt.sum
  intro k _
  exact (b.property.2.1 i z hz (e.coord k)).mul
    ((dag_mem P c (r' := fun a => star (r a)) (fun _ => rfl)).2.1 i z hz
      (P.reduction.pair (e k)))

private theorem gaugeMetric_glue (i k : ι) (x : X) (hi : x ∈ (j.e i).source)
    (hk : x ∈ (j.e k).source) (a : ℂ) (u v : L) :
    P.reduction.pair (a • J.g i k x u) (P.dag i (j.e i x) (a • J.g i k x v)) =
      (‖a‖ ^ 2 : ℝ) • P.reduction.pair u (P.dag k (j.e k x) v) := by
  rw [gaugeDag_smul,dag_glue P i k x hi hk,map_smul P.reduction.pair,LinearMap.smul_apply,map_smul,
    P.reduction.transitionPair i k x hi hk,smul_smul,Complex.mul_conj',
    Complex.real_smul]
  simp only [smul_eq_mul,Complex.ofReal_pow]

theorem gauge_isDensity (u v : Bar J × Hol J) : IsDensity j (gaugeDensity P u v) := by
  constructor
  · intro i z hz
    have h := ((gaugeMetric_cont P i z hz u.1 v.1).add
      (gaugeMetric_cont P i z hz u.2 v.2))
    exact Complex.continuous_re.continuousAt.comp h
  · intro i k x hi hk
    rw [gaugeDensity,gaugeDensity,u.1.property.2.2 i k x hi hk,v.1.property.2.2 i k x hi hk,
      u.2.property.2.2 i k x hi hk,v.2.property.2.2 i k x hi hk,
      gaugeMetric_glue P i k x hi hk,gaugeMetric_glue P i k x hi hk,
      norm_star,id_eq,← smul_add]
    rw [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem gaugeMetric_nonneg (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (v : L) :
    0 ≤ (P.reduction.pair v (P.dag i z v)).re := by
  by_cases h : v = 0
  · simp [h]
  rw [P.reduction.symmetric]
  exact (fiberMetric_pos P i z hz v h).le

theorem gaugeDensity_nonneg (u : Bar J × Hol J) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    0 ≤ gaugeDensity P u u i z :=
  add_nonneg (gaugeMetric_nonneg P i z hz _) (gaugeMetric_nonneg P i z hz _)

variable [CompactSpace X] [T2Space X]

def gaugePair (u v : Bar J × Hol J) : ℝ :=
  chartIntegral j (gaugeDensity P u v)

theorem gaugePair_nonneg (u : Bar J × Hol J) : 0 ≤ gaugePair P u u :=
  chartIntegral_nonneg j (gaugeDensity_nonneg P u)

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end