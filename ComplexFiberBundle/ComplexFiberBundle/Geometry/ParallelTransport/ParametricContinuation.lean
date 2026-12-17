import ComplexFiberBundle.Geometry.ParallelTransport.HolomorphicEvolution

/-! Joint dependence in a moving atlas by two-sided continuation. -/

open TopologicalSpace Set Filter Metric
open NonlinearHodge NonlinearHodge.PaperGeometry
open NzLean.HolomorphicConnections.Definition310
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplexFiberBundle.Geometry.ParallelTransport.Radial

set_option maxHeartbeats 2400000

universe u v w

variable {M : Type u} [NormedAddCommGroup M] [NormedSpace ℂ M]
  {Z : Type v} [TopologicalSpace Z] [T2Space Z] [ChartedSpace M Z]

/-- Propagation in a moving atlas. A neighborhood of the parameter is
only needed for the equation, never for a priori chart containment. -/
theorem continueHolomorphic (F : Type u) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (I : ModelWithCorners ℂ M M) (G : Type u) [NormedAddCommGroup G] [NormedSpace ℂ G]
    {D : Type w} [TopologicalSpace D] [ChartedSpace G D]
    (c : D → ℝ → Z) (a : D)
    (hc : ∀ᶠ y in 𝓝 a, ContinuousOn (c y) timeInterval)
    (charts : ∀ p ∈ timeInterval,
      ∃ (e : OpenPartialHomeomorph Z F) (V : F → F),
        c a p ∈ e.source ∧ MDifferentiableOn I 𝓘(ℂ,F) e e.source ∧
        MDifferentiableOn 𝓘(ℂ,F) I e.symm e.target ∧
        DifferentiableOn ℂ V e.target ∧
        ∀ᶠ y in 𝓝 a, ∀ r ∈ timeInterval, c y r ∈ e.source →
          HasDerivWithinAt (fun q => e (c y q)) (V (e (c y r))) timeInterval r)
    {s : ℝ} (hs : s ∈ timeInterval)
    (start : MDifferentiableAt 𝓘(ℂ,G) I (fun y => c y s) a) :
    ∀ t ∈ timeInterval, MDifferentiableAt 𝓘(ℂ,G) I (fun y => c y t) a := by
  let Good (t : ℝ) := MDifferentiableAt 𝓘(ℂ,G) I (fun y => c y t) a
  have hT : Convex ℝ timeInterval := convex_Icc 0 1
  apply propagateOnInterval hT.isPreconnected Good _ hs start
  intro p hp
  obtain ⟨e,V,hx,he,hi,hv,hode⟩ := charts p hp
  obtain ⟨K,B,U,hK,hpK,hcv,hB,hxB,hU,law⟩ := evolution e hv p hx
  let J := K ∩ timeInterval
  let Ready (r : ℝ) := r ∈ J ∧ c a r ∈ e.source ∧ e (c a r) ∈ B
  have hpR : Ready p := ⟨⟨hpK,hp⟩,hx,hxB⟩
  have near : ∀ᶠ q in 𝓝[timeInterval] p, Ready q := by
    have hca : Tendsto (c a) (𝓝[timeInterval] p) (𝓝 (c a p)) := hc.self_of_nhds p hp
    have hc' : Tendsto e (𝓝 (c a p)) (𝓝 (e (c a p))) := e.continuousAt hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hK.mem_nhds hpK), self_mem_nhdsWithin,
      hca.eventually (e.open_source.eventually_mem hx),
      (hc'.comp hca).eventually (hB.eventually_mem hxB)] with q hq hq' hm hn
    exact ⟨⟨hq,hq'⟩,hm,hn⟩
  have step (r : ℝ) (hr : Ready r) (t : ℝ) (ht : Ready t) (gr : Good r) : Good t := by
    have hs' := hr.2.1
    have de : MDifferentiableAt I 𝓘(ℂ,F) e (c a r) :=
      (he _ hs').mdifferentiableAt (e.open_source.mem_nhds hs')
    have d₀ : MDifferentiableAt 𝓘(ℂ,G) 𝓘(ℂ,F) (fun y => e (c y r)) a := de.comp a gr
    have d₁ : MDifferentiableAt 𝓘(ℂ,G) 𝓘(ℂ,F)
        (fun y => U r t (e (c y r))) a :=
      (mdifferentiableAt_iff_differentiableAt.mpr (hU r hr.1.1 t ht.1.1 _ hr.2.2)).comp a d₀
    have agree : ∀ᶠ y in 𝓝 a, c y t ∈ e.source ∧ e (c y t) = U r t (e (c y r)) := by
      filter_upwards [hc,hode,gr.continuousAt.eventually (e.open_source.eventually_mem hs'),
        d₀.continuousAt.eventually (hB.eventually_mem hr.2.2)] with y cy dy hy hy'
      exact law J (hcv.inter hT) inter_subset_left (c y) (cy.mono inter_subset_right)
        (fun q hq h => (dy q hq.2 h).mono inter_subset_right) r hr.1 hy hy' t ht.1
    have mem : U r t (e (c a r)) ∈ e.target :=
      agree.self_of_nhds.2 ▸ e.map_source ht.2.1
    have di := (hi _ mem).mdifferentiableAt (e.open_target.mem_nhds mem)
    apply (di.comp a d₁).congr_of_eventuallyEq
    filter_upwards [agree] with y hy
    change c y t = e.symm (U r t (e (c y r)))
    rw [← hy.2,e.left_inv hy.1]
  exact near.mono fun q hq => ⟨step p hpR q hq,step q hq p hpR⟩

end ComplexFiberBundle.Geometry.ParallelTransport.Radial
end
