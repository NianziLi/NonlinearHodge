import ComplexFiberBundle.Geometry.WeilCriterion.WeilCurveFrames
import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilKernelProjection

/-! # A local kernel projection in a holomorphic curve chart -/

noncomputable section

open Filter TopologicalSpace Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.Remak

local notation "IC" => 𝓘(ℂ, ℂ)

/-- The projection onto the generic kernel extends holomorphically
across the base point. The kernel is allowed to jump there. -/
theorem CurveFrames.local_kernel_projection {S ι V : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] {O : ι → Opens S}
    {J : ι → ι → S → ℂ →L[ℂ] ℂ} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (e : CurveFrames O J) {i : ι} {s : S} (hs : s ∈ O i)
    {B : S → V →L[ℂ] V} (hb : MDifferentiableOn IC 𝓘(ℂ,V →L[ℂ] V) B (O i)) :
    ∃ P : S → V →L[ℂ] V, (∀ᶠ t in 𝓝 s, MDifferentiableAt IC 𝓘(ℂ,V →L[ℂ] V) P t) ∧
      ∀ᶠ t in 𝓝[≠] s, ∀ x, (B t (P t x) = 0) ∧ (B t x = 0 → P t x = x) := by
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  have diff : DifferentiableOn ℂ (B ∘ (e.chart i).symm) (e.chart i).target := by
    intro z hz
    have hz' : (e.chart i).symm z ∈ (O i : Set S) := by
      rw [← e.source]
      exact (e.chart i).map_target hz
    have h := e.in_chart hz' (hb.mdifferentiableAt ((O i).isOpen.mem_nhds hz'))
    rw [(e.chart i).right_inv hz] at h
    exact h.differentiableWithinAt
  have hm := (e.chart i).map_source (e.mem hs)
  obtain ⟨P,hP,hker⟩ := kernel_projection (diff.analyticAt ((e.chart i).open_target.mem_nhds hm))
  have hc : Tendsto (e.chart i) (𝓝 s) (𝓝 (e.chart i s)) := (e.chart i).continuousAt (e.mem hs)
  refine ⟨P ∘ (e.chart i), ?_, ?_⟩
  · filter_upwards [(O i).isOpen.mem_nhds hs, hc.eventually hP.eventually_analyticAt] with t ht h
    exact h.differentiableAt.mdifferentiableAt.comp t
      ((e.hol i).mdifferentiableAt ((O i).isOpen.mem_nhds ht))
  · rw [eventually_nhdsWithin_iff] at hker ⊢
    filter_upwards [(O i).isOpen.mem_nhds hs, hc.eventually hker] with t ht h
    intro ht'
    have hne : e.chart i t ≠ e.chart i s :=
      fun eq => ht' ((e.chart i).injOn (e.mem ht) (e.mem hs) eq)
    simpa only [Function.comp_apply, (e.chart i).left_inv (e.mem ht)] using h hne

end NonlinearHodge.PaperGeometry.Weil.Remak
