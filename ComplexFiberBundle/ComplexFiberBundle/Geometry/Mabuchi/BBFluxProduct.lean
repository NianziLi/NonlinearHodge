import Mathlib

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] [CompactSpace X]
  {K : Set X} {h : ℝ × X → ℝ}

omit [BorelSpace X] [T2Space X] [CompactSpace X] [TopologicalSpace X] in
private theorem strip_ae (μ : Measure X) [IsFiniteMeasure μ] (hK : MeasurableSet K) :
    ∀ᵐ z ∂(volume.restrict (Ioc (0:ℝ) 1) + Measure.dirac 0 + Measure.dirac 1).prod
      (μ.restrict K), z ∈ Icc (0:ℝ) 1 ×ˢ K := by
  have hi : ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) 1) + Measure.dirac 0 + Measure.dirac 1),
      t ∈ Icc (0:ℝ) 1 := by
    simp only [ae_add_measure_iff,ae_dirac_eq,eventually_pure]
    exact ⟨⟨(ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht,
      ⟨le_rfl,zero_le_one⟩⟩,⟨zero_le_one,le_rfl⟩⟩
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod hK)).mpr
  filter_upwards [hi] with t ht
  filter_upwards [ae_restrict_mem hK] with y hy
  exact ⟨ht,hy⟩

private theorem strip_integrable (μ : Measure X) [IsFiniteMeasure μ]
    (hK : IsClosed K) (hh : Continuous h) :
    Integrable h ((volume.restrict (Ioc (0:ℝ) 1) + Measure.dirac 0 + Measure.dirac 1).prod
      (μ.restrict K)) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (strip_ae μ hK.measurableSet)]
  exact hh.continuousOn.integrableOn_compact (isCompact_Icc.prod hK.isCompact)

/-- Fubini with a unit atom at each end. -/
theorem strip_integral (μ : Measure X) [IsFiniteMeasure μ] (hK : IsClosed K)
    (hh : Continuous h) :
    (∫ z, h z ∂(volume.restrict (Ioc (0:ℝ) 1) + Measure.dirac 0 + Measure.dirac 1).prod
      (μ.restrict K)) =
    (∫ t in (0:ℝ)..1, ∫ y in K, h (t,y) ∂μ) +
      (∫ y in K, h (0,y) ∂μ) + (∫ y in K, h (1,y) ∂μ) := by
  have hi := strip_integrable μ hK hh
  obtain ⟨h₀,h₁⟩ := integrable_add_measure.mp hi.integral_prod_left
  obtain ⟨h₀',h₀''⟩ := integrable_add_measure.mp h₀
  rw [integral_prod h hi,integral_add_measure h₀ h₁,integral_add_measure h₀' h₀'',
    integral_dirac,integral_dirac,intervalIntegral.integral_of_le zero_le_one]

theorem strip_integral_bound (μ : Measure X) [IsFiniteMeasure μ] (hK : IsClosed K)
    (hh : Continuous h) {ε : ℝ} (he : ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ K, h (t,y) ≤ ε) :
    (∫ z, h z ∂(volume.restrict (Ioc (0:ℝ) 1) + Measure.dirac 0 + Measure.dirac 1).prod
      (μ.restrict K)) ≤
    ((volume.restrict (Ioc (0:ℝ) 1) + Measure.dirac 0 + Measure.dirac 1).prod
      (μ.restrict K)).real univ * ε := by
  have hi := strip_integrable μ hK hh
  have hle := integral_mono_ae hi (integrable_const ε)
    ((strip_ae μ hK.measurableSet).mono fun z hz => he z.1 hz.1 z.2 hz.2)
  simpa only [integral_const,smul_eq_mul] using hle


end ComplexFiberBundle.Geometry.Mabuchi.BB
end
