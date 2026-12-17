import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Set Filter
open scoped Manifold ContDiff Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation

/-- Coordinate-ball argument for the local marking step in the proof of
Theorem 6.32, Nonlinear harmonic bundles, source line 2851. Smoothness is
required only on the closed parameter interval. -/
theorem smoothPathToNearby (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : Type*} [TopologicalSpace B] [ChartedSpace V B]
    [IsManifold 𝓘(ℝ, V) ∞ B] (b : B) :
    ∀ᶠ c in 𝓝 b, ∃ γ : ℝ → B,
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ γ (Icc (0 : ℝ) 1) ∧
      γ 0 = b ∧ γ 1 = c := by
  let e := chartAt V b
  have hb : b ∈ e.source := mem_chart_source V b
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (e.open_target.mem_nhds (e.map_source hb))
  have hs : ∀ᶠ c in 𝓝 b, c ∈ e.source := e.open_source.mem_nhds hb
  have hu : ∀ᶠ z in 𝓝 (e b), z ∈ Metric.ball (e b) r :=
    Metric.ball_mem_nhds _ hr
  have hd : ∀ᶠ c in 𝓝 b, e c ∈ Metric.ball (e b) r :=
    (e.continuousAt hb).tendsto.eventually hu
  refine (hs.and hd).mono ?_
  intro c hc
  obtain ⟨hcs, hdist⟩ := hc
  rw [Metric.mem_ball, dist_eq_norm] at hdist
  let l : ℝ → V := fun t => t • (e c - e b) + e b
  have hl : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ l := by
    apply contMDiff_iff_contDiff.mpr
    have hi : ContDiff ℝ ∞ (fun t : ℝ => t) := contDiff_id
    have hv : ContDiff ℝ ∞ (fun _ : ℝ => e c - e b) := contDiff_const
    have ha : ContDiff ℝ ∞ (fun _ : ℝ => e b) := contDiff_const
    exact (hi.smul hv).add ha
  have hm : MapsTo l (Icc (0 : ℝ) 1) e.target := by
    intro t ht
    apply hsub
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [l]
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hdist
  have he : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ e.symm e.target :=
    contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (n := ∞) (x := b)
  refine ⟨e.symm ∘ l, he.comp hl.contMDiffOn hm, ?_, ?_⟩
  · change e.symm (l 0) = b
    simp only [l, zero_smul, zero_add, e.left_inv hb]
  · change e.symm (l 1) = c
    simp only [l, one_smul, sub_add_cancel, e.left_inv hcs]

end ComplexFiberBundle.Geometry.HodgeVariation
