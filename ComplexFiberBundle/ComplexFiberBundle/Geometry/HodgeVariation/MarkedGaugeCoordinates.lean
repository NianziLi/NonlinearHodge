import ComplexFiberBundle.Geometry.HodgeVariation.MovingGaugeParameter
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedCenterConvergence

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open CompactJet

open TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open SurfaceMarking SurfaceMarking.MarkedSeparation ProductChart ProductChart.MarkedCoordinates
open scoped Manifold ContinuousMap

variable {A α : Type*} [Group A] [Fintype α] {W : α → Set ℂ}
    {μ : ∀ a, Measure (W a)} {n : ℕ}
variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    {B κ ν : Type*} [TopologicalSpace B]
    {D : Charts S (Fin 2 → ℝ) κ} {N : ComplexBase B}
    {c : B → ν → OpenPartialHomeomorph S ℂ} {g : ℕ}
    {a b : ℕ → B} {t : B}
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]

/-- The base components of the displacement are obtained from the actual
marked isomorphisms. The other components are the chart differences of
the normalized vertical maps. No derivative bounds for either are required. -/
theorem GaugeCoordinates.small_of_marked (C : GaugeCoordinates A μ n) {u : ℕ → A}
    (hu : ∀ᶠ m in atTop, u m ∈ C.dom)
    (h : MarkedCoordinates N D c) (hg : HasGenus S g) (h2 : 2 ≤ g)
    (ha : Tendsto a atTop (𝓝 t)) (hb : Tendsto b atTop (𝓝 t))
    (σ : ℕ → S ≃ₜ S)
    (hf : ∀ᶠ m in atTop, HolIn c (a m) (b m) (σ m))
    (hi : ∀ᶠ m in atTop, HolIn c (b m) (a m) (σ m).symm)
    (hm : ∀ᶠ m in atTop, (⟨σ m,(σ m).continuous⟩ : C(S,S)).Homotopic (ContinuousMap.id S))
    (i : α → ν) (ℓ : α → (ℂ × Z) →L[ℂ] ℂ) (U : α → Set ℂ)
    (ho : ∀ k, IsOpen (U k)) (hw : ∀ k, IsCompact (W k))
    (hs : ∀ k, W k ⊆ U k) (ht : ∀ k, U k ⊆ (c t (i k)).target)
    (v : α → ℕ → ℂ → Z)
    (hv : ∀ k, TendstoLocallyUniformlyOn (v k) (fun _ => 0) atTop (U k))
    (hd : ∀ k z, z ∈ U k → ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z,
      DifferentiableAt ℂ (v k p.1) p.2)
    (he : ∀ k, ∀ᶠ m in atTop, ∀ z ∈ W k, ∀ᶠ x in 𝓝 z,
      C.coord (u m) k x =
        ℓ k (c (b m) (i k) (σ m ((c (a m) (i k)).symm x)) - x,v k m x)) :
    C.Small u := by
  let y (k : α) (m : ℕ) := (c (b m) (i k)) ∘ σ m ∘ (c (a m) (i k)).symm
  let F (k : α) (m : ℕ) (z : ℂ) := (y k m z,v k m z)
  let f (_ : α) (z : ℂ) := (z,(0:Z))
  have hbase (k : α) (z : ℂ) (hz : z ∈ U k) :
      Tendsto (fun p : ℕ × ℂ => y k p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 z) ∧
      ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z, DifferentiableAt ℂ (y k p.1) p.2 := by
    have hz' := ht k hz
    have hx := (c t (i k)).map_target hz'
    have h' := h.center_coordinate hg h2 ha hb σ hf hi hm (i k) (i k) _ hx hx
    rw [(c t (i k)).right_inv hz'] at h'
    exact ⟨h'.2,h'.1.mono fun _ hp => hp.2.2⟩
  refine C.small_of_moving hu F f ℓ U ho hw hs ?_ ?_ ?_
  · intro k z hz
    have hv' : Tendsto (fun p : ℕ × ℂ => v k p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have he := (ho k).tendstoLocallyUniformlyOn_iff_forall_tendsto.mp (hv k) z hz
      filter_upwards [he.eventually (Metric.dist_mem_uniformity hε)] with p hp
      exact (dist_comm _ _).trans_lt hp
    exact (hbase k z hz).1.prodMk_nhds hv'
  · intro k z hz
    filter_upwards [(hbase k z hz).2,hd k z hz] with p hy hv'
    exact hy.prodMk hv'
  · intro k
    filter_upwards [he k] with m h'
    intro z hz
    filter_upwards [h' z hz] with x hx
    change C.coord (u m) k x = ℓ k (y k m x - x,v k m x - 0)
    rw [sub_zero]
    exact hx

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
