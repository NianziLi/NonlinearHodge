import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatRiemannianCharts

/-! Uniform lower bounds for coordinate metrics along a compact set. -/

noncomputable section
open Set Metric
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
open Parabolic CompactRealFormMetricDescent

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {X : Type*} [TopologicalSpace X]

/-- The reciprocal of a positive quadratic form is bounded on the product
of the compact set and the unit sphere. Using an upper bound also covers
an empty product, in particular a zero-dimensional vector space. -/
theorem bilinear_coercive {G : X → Bil F} {K : Set X} (hK : IsCompact K)
    (hG : ContinuousOn G K) (hp : ∀ x ∈ K, ∀ v, v ≠ 0 → 0 < G x v v) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ K, ∀ v : F, ‖v‖ ^ 2 ≤ c * G x v v := by
  let S := K ×ˢ sphere (0:F) 1
  have hS : IsCompact S := hK.prod (isCompact_sphere _ _)
  let Q := fun p : X × F => G p.1 p.2 p.2
  have hfst : ContinuousOn Prod.fst S := continuous_fst.continuousOn
  have hQ : ContinuousOn Q S :=
    ((hG.comp hfst (fun _ hx => hx.1)).clm_apply
      continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  have hpos (p : X × F) (h : p ∈ S) : 0 < Q p := by
    apply hp _ h.1
    apply norm_ne_zero_iff.mp
    rw [mem_sphere_zero_iff_norm.mp h.2]
    exact one_ne_zero
  have hinv : ContinuousOn (fun p => (Q p)⁻¹) S := hQ.inv₀ (fun p h => (hpos p h).ne')
  obtain ⟨C,hC⟩ := hS.bddAbove_image hinv
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x hx v
  by_cases hv : v = 0
  · simp [hv]
  let w := ‖v‖⁻¹ • v
  have hn := norm_ne_zero_iff.mpr hv
  have hs : (x,w) ∈ S := by
    refine ⟨hx,?_⟩
    rw [mem_sphere_zero_iff_norm, show w = ‖v‖⁻¹ • v from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
  have hm : (Q (x,w))⁻¹ ≤ max C 0 :=
    (hC (mem_image_of_mem _ hs)).trans (le_max_left _ _)
  have hb : 1 ≤ max C 0 * G x w w := (inv_le_iff_one_le_mul₀ (hpos _ hs)).mp hm
  have hw : ‖v‖ • w = v := smul_inv_smul₀ hn _
  have he : G x v v = ‖v‖ ^ 2 * G x w w := by
    calc
      _ = G x (‖v‖ • w) (‖v‖ • w) := by rw [hw]
      _ = _ := by simp only [map_smul, smul_apply,smul_eq_mul]; ring
  rw [he, mul_left_comm]
  exact le_mul_of_one_le_right (sq_nonneg _) hb

/-- In a single target chart the same constant controls all tangent vectors
over a compact parameter set. -/
theorem metricInChart_coercive {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y] {m : Y → Bil F} (hm : IsSmoothRiemannianMetric F m)
    {K : Set X} (hK : IsCompact K) {φ : X → Y} (hφ : ContinuousOn φ K) (y : Y)
    (ht : ∀ x ∈ K, φ x ∈ (chartAt F y).source) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ K, ∀ v : F,
      ‖v‖ ^ 2 ≤ c * metricInChart m y (chartAt F y (φ x)) v v := by
  apply bilinear_coercive (G := fun x => metricInChart m y (chartAt F y (φ x))) hK
  · intro x hx
    have hc : ContinuousAt (fun z => metricInChart m y (chartAt F y z)) (φ x) :=
      (metricInChart_smooth hm y _ (ht x hx)).continuousAt.comp
        ((chartAt F y).continuousAt (ht x hx))
    exact hc.comp_continuousWithinAt (hφ x hx)
  · intro x hx
    exact chart_positive hm.2.1 y ((chartAt F y).map_source (ht x hx))

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
