import ComplexFiberBundle.Geometry.Mabuchi.StripApproximationData

noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace StripSum

variable {E F : Type} [MetricSpace E] [NormedAddCommGroup F]
    {K : Set E} {f : E → F} {u : ℕ → E → F}

/-- Uniform convergence, tested along moving points in a compact set. -/
def Moves (K : Set E) (u : ℕ → E → F) (f : E → F) : Prop :=
  ∀ (j : ℕ → ℕ), Tendsto j atTop atTop → ∀ (x : ℕ → E) (p : E), p ∈ K →
    (∀ i, x i ∈ K) → Tendsto x atTop (𝓝 p) →
    Tendsto (fun i => u (j i) (x i)) atTop (𝓝 (f p))

theorem uniform_moves (h : TendstoUniformlyOn u f atTop K)
    (hc : ∀ j, ContinuousOn (u j) K) : Moves K u f := by
  have hcf := h.continuousOn (Eventually.of_forall hc).frequently
  intro j hj x p hp hx ht
  have hs : TendstoUniformlyOn (fun i => u (j i)) f atTop K := by
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      hj.eventually (Metric.tendstoUniformlyOn_iff.mp h ε hε)
  exact hs.tendsto_comp (hcf p hp) (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hx⟩)

theorem Moves.uniform (h : Moves K u f) (hK : IsCompact K) (hf : ContinuousOn f K) :
    TendstoUniformlyOn u f atTop K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  by_contra hbad
  rw [eventually_atTop] at hbad
  push Not at hbad
  choose j hj x hx he using hbad
  obtain ⟨p,hp,σ,hσ,ht⟩ := hK.tendsto_subseq hx
  have hJ : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have h₁ := h (j ∘ σ) (hJ.comp hσ.tendsto_atTop) (x ∘ σ) p hp (fun i => hx (σ i)) ht
  have h₂ : Tendsto (fun i => f (x (σ i))) atTop (𝓝 (f p)) :=
    (hf p hp).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall (fun i => hx (σ i))⟩)
  have hd := h₂.dist h₁
  rw [dist_self] at hd
  obtain ⟨i,hi⟩ := (hd.eventually (gt_mem_nhds hε)).exists
  exact (he (σ i)).not_gt hi

theorem uniform_bound (h : TendstoUniformlyOn u f atTop K) (hK : IsCompact K)
    (hc : ∀ j, ContinuousOn (u j) K) : ∃ C : ℝ, ∀ j, ∀ p ∈ K, ‖u j p‖ ≤ C := by
  have hf := h.continuousOn (Eventually.of_forall hc).frequently
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hf
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h 1 one_pos)
  choose b hb using fun j => hK.exists_bound_of_continuousOn (hc j)
  obtain ⟨M,hM⟩ := ((Set.finite_Iic J).image b).bddAbove
  refine ⟨max M (B+1),fun j p hp => ?_⟩
  rcases le_total j J with hs|hs
  · exact le_max_of_le_left ((hb j p hp).trans (hM ⟨j,hs,rfl⟩))
  · refine le_max_of_le_right ?_
    have hh := dist_triangle (u j p) (f p) 0
    rw [dist_zero_right,dist_zero_right,dist_comm] at hh
    linarith [hJ j hs p hp,hB p hp]

end StripSum
end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
