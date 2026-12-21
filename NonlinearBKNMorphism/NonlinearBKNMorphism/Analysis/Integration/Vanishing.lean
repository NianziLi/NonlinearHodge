import NonlinearBKNMorphism.Analysis.Integration.Balanced

/-!
# A sign-definite divergence on a compact manifold

A density chart transfers compactly supported test functions to Haar
measure. This implies full support, without a hypothesis on the support of
the volume. A divergence which vanishes almost everywhere then vanishes
everywhere. Only the coordinate derivatives of the weighted vector field
need be continuous. The Jacobian need only be positive on the chart.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open MeasureTheory Measure Filter
open scoped Manifold Topology

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [TopologicalSpace S] [MeasurableSpace S]
    {μ : Measure S} {ν : Measure B}

namespace DensityChart

theorem open_ne_zero [BorelSpace B] [FiniteDimensional ℝ B] [IsAddHaarMeasure ν]
    (c : DensityChart μ ν) {U : Set S} (ho : IsOpen U) {s : S}
    (hs : s ∈ c.chart.source) (hu : s ∈ U) : μ U ≠ 0 := by
  let R := c.chart.target ∩ c.chart.symm ⁻¹' U
  have he : c.chart s ∈ R := ⟨c.chart.map_source hs, by
    rw [Set.mem_preimage, c.chart.left_inv hs]
    exact hu⟩
  obtain ⟨K, hk, hki, hkr⟩ :=
    exists_compact_subset (c.chart.isOpen_inter_preimage_symm ho) he
  obtain ⟨f, hf, hz, hc, hb⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := c.chart s)) isOpen_interior.isClosed_compl
    (Set.disjoint_singleton_left.mpr (not_not.mpr hki))
  have hsub : tsupport f ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro y hy
    by_contra hn
    exact hy (hz (show y ∈ (interior K)ᶜ from fun h => hn (interior_subset h)))
  have hpos : 0 < ∫ y, f y ∂ν :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hc
      (fun y => (hb y).1) ((hf (Set.mem_singleton _)).trans_ne one_ne_zero)
  have htr := (c.transfer f f.continuous hc
    (fun _ hy => (hkr (hsub hy)).1)).2
  intro hU
  have hnull : ∀ᵐ t ∂μ, t ∉ U := by simpa [ae_iff] using hU
  apply hpos.ne'
  rw [← htr]
  apply integral_eq_zero_of_ae
  filter_upwards [hnull] with t ht
  by_cases hh : t ∈ c.chart.source
  · have hzero : f (c.chart t) = 0 := by
      by_contra hn
      have hv := (hkr (hsub (subset_tsupport f hn))).2
      rw [Set.mem_preimage, c.chart.left_inv hh] at hv
      exact ht hv
    simp [hzero]
  · simp [c.outside t hh]

end DensityChart

namespace VolumeAtlas

variable [ChartedSpace B S] (A : VolumeAtlas μ ν)

theorem covers (s : S) : ∃ i, s ∈ (A.patch i).chart.source := by
  by_contra! hn
  have h : ∀ i, A.weight i s = 0 := fun i => by
    by_contra ne
    exact hn i (A.subordinate i (subset_tsupport _ ne))
  have hp := A.partition s
  simp [h] at hp

include A in
theorem openPos [BorelSpace B] [FiniteDimensional ℝ B] [IsAddHaarMeasure ν] :
    μ.IsOpenPosMeasure := by
  constructor
  rintro U ho ⟨s,hs⟩
  obtain ⟨i,hi⟩ := A.covers s
  exact (A.patch i).open_ne_zero ho hi hs

variable {A} {V : (s : S) → TangentSpace 𝓘(ℝ,B) s} {ρ : S → ℝ}

theorem HasDivergence.zero_of_ae (h : A.HasDivergence V ρ)
    [OpensMeasurableSpace S] [μ.IsOpenPosMeasure] (hae : ρ =ᵐ[μ] 0) (s : S) : ρ s = 0 := by
  obtain ⟨i, hi⟩ := A.covers s
  let c := A.patch i
  let g (t : S) := ∑ j, fderiv ℝ (A.weighted V i j) (c.chart t) (A.basis j)
  have hg : ContinuousOn g c.chart.source := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    unfold ContinuousAt g
    apply tendsto_finsetSum
    intro j _
    exact (((h.regular i j _ (c.chart.map_source ht)).continuousAt_fderiv
      one_ne_zero).comp (c.chart.continuousAt ht)).clm_apply continuousAt_const
  have hne : ∀ᵐ t ∂μ.restrict c.chart.source, g t = 0 := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem c.chart.open_source.measurableSet] with t ht htc
    exact (mul_eq_zero.mp ((h.formula i t htc).symm.trans ht)).resolve_left
        (c.positive t htc).ne'
  have hs : g s = 0 := Measure.eqOn_of_ae_eq (g := fun _ => (0 : ℝ)) hne hg
    continuousOn_const (by rw [c.chart.open_source.interior_eq]; exact subset_closure) hi
  rw [h.formula i s hi]
  exact mul_eq_zero_of_right _ hs

theorem HasDivergence.vanish [BorelSpace B] [FiniteDimensional ℝ B] [IsAddHaarMeasure ν]
    [OpensMeasurableSpace S] (h : A.HasDivergence V ρ)
    (hn : ∀ s, ρ s ≤ 0) (s : S) : ρ s = 0 := by
  let _ := A.openPos
  obtain ⟨hi, hz⟩ := h.stokes
  apply h.zero_of_ae _ s
  have he := (integral_eq_zero_iff_of_nonneg (f := -ρ)
    (fun t => neg_nonneg.mpr (hn t)) hi.neg).mp (by simp [integral_neg, hz])
  filter_upwards [he] with t ht
  simpa using ht

end VolumeAtlas
end NonlinearBKNMorphism.Bochner
