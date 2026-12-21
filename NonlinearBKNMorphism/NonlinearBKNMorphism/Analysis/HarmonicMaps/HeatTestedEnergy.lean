import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatEnergyVariation
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatDivergenceTest

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Manifold Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open Hadamard CompactRealFormMetricDescent

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X E Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]
    {g : X → Bil E} {h : Y → Bil F} {u : X × ℝ → Y} {a b : X × ℝ → ℝ}


variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E]

/-- A spatial test may be supported in any compact subset on which the
two coordinate charts apply at time t. All three terms are integrable. -/
theorem MetricHeatFlow.testEnergyVariation
    (H : MetricHeatFlow g h u a b)
    (hG : IsSmoothRiemannianMetric E g) (hH : IsSmoothRiemannianMetric F h)
    (x : X) (y : Y) (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1)
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (hs : ∀ z ∈ tsupport χ, z ∈ (chartAt E x).target ∧
      u ((chartAt E x).symm z,t) ∈ (chartAt F y).source) :
    let P := fun w : E × ℝ => ((chartAt E x).symm w.1,w.2)
    let v := chartAt F y ∘ u ∘ P
    let G := metricInChart g x
    let D := metricInChart h y
    let J := heatCurrent G D v
    let ρ := volumeDensityInChart g x
    let μ := (Module.finBasis ℝ E).addHaar
    let de := fun z => ρ z * (χ z * deriv (fun s => a ((chartAt E x).symm z,s)) t)
    let q := fun z => ρ z * (χ z * b ((chartAt E x).symm z,t))
    let j := fun z => ρ z * fderiv ℝ χ z (J (z,t))
    Integrable de μ ∧ Integrable q μ ∧ Integrable j μ ∧
      (∫ z, de z ∂μ) = -2 * (∫ z, q z ∂μ) - 2 * (∫ z, j z ∂μ) := by
  intro P v G D J ρ μ de q j
  have hw (z) (hz : z ∈ tsupport χ) := H.energyRegular hG hH x y
    (p := (z,t)) ⟨(hs z hz).1,ht⟩ (hs z hz).2
  let L := fun z : E => χ z * ∑ i,
    fderiv ℝ (densityFlux G J i) (z,t) (Module.finBasis ℝ E i,0)
  have htest : Integrable L μ ∧ Integrable j μ ∧ (∫ z, L z ∂μ) = -(∫ z, j z ∂μ) :=
    test_density_divergence t χ hχ hk ρ J (fun z hz => (hw z hz).2.2.2)
  have iq : Integrable q μ := by
    have hρ : ContinuousOn ρ (tsupport χ) :=
      (continuousOn_volumeDensityInChart hG x).mono fun z hz => (hs z hz).1
    have hq : ContinuousOn (fun z => b ((chartAt E x).symm z,t)) (tsupport χ) := by
      intro z hz
      have hc : ContinuousAt (fun w : E => (w,t)) z :=
        (continuous_id.prodMk continuous_const).continuousAt
      exact (ContinuousAt.comp (f := fun w : E => (w,t)) (g := b ∘ P)
        (hw z hz).2.1.continuousAt hc).continuousWithinAt
    exact ((hρ.mul (hχ.continuous.continuousOn.mul hq)).integrableOn_compact hk
      (μ := μ)).integrable_of_forall_notMem_eq_zero (fun z hz => by
        simp [image_eq_zero_of_notMem_tsupport hz])
  have he : de = fun z => 2 * L z - 2 * q z := by
    funext z
    by_cases hz : z ∈ tsupport χ
    · have h := H.energyVariation hG hH x y (p := (z,t)) ⟨(hs z hz).1,ht⟩ (hs z hz).2
      have hc : HasDerivAt (fun s : ℝ => (z,s)) (0,1) t :=
        (hasDerivAt_const t z).prodMk (hasDerivAt_id' t)
      have hd : deriv (fun s => a ((chartAt E x).symm z,s)) t =
          fderiv ℝ (a ∘ P) (z,t) (0,1) :=
        (((hw z hz).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hc).deriv
      change ρ z * (fderiv ℝ (a ∘ P) (z,t) (0,1) + 2 * b ((chartAt E x).symm z,t)) =
        2 * ∑ i, fderiv ℝ (densityFlux G J i) (z,t) (Module.finBasis ℝ E i,0) at h
      dsimp only [de,L,q]
      rw [hd]
      linear_combination χ z * h
    · simp [de,L,q,image_eq_zero_of_notMem_tsupport hz]
  rw [he]
  refine ⟨(htest.1.const_mul _).sub (iq.const_mul _),iq,htest.2.1,?_⟩
  rw [integral_sub (htest.1.const_mul _) (iq.const_mul _), integral_const_mul,
    integral_const_mul, htest.2.2]
  ring

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
