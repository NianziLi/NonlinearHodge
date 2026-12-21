import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.DiscreteSubset

/-!
# The finite map in Example 5.28

In complex charts a holomorphic map is locally constant, or it maps
neighborhoods to neighborhoods and the point is isolated in its fiber.
The interior of each fiber is therefore clopen. Connectedness of the source
excludes the first alternative for a nonconstant map. Compactness is used
only to close the image and turn discrete fibers into finite fibers.
-/

open Set Filter Topology
open scoped Manifold
namespace NonlinearBKNMorphism.Subexamples.MultiSection

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) 1 M]
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]
    {π : M → S}

/-- Transfer the local holomorphic alternatives through the two charts.
There is no hypothesis on the value of the derivative. -/
private theorem curve_map_local (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) (x : M) :
    (∀ᶠ y in 𝓝 x, π y = π x) ∨
      (𝓝 (π x) ≤ map π (𝓝 x) ∧ ∀ᶠ y in 𝓝 x, π y = π x → y = x) := by
  let a := chartAt ℂ x
  let b := chartAt ℂ (π x)
  let f : ℂ → ℂ := b ∘ π ∘ a.symm
  have ha : x ∈ a.source := mem_chart_source _ _
  have hb : π x ∈ b.source := mem_chart_source _ _
  have hf : f (a x) = b (π x) := by simp only [f, Function.comp_apply, a.left_inv ha]
  have hnear : ∀ᶠ y in 𝓝 x, π y ∈ b.source :=
    hπ.continuous.continuousAt (b.open_source.mem_nhds hb)
  have hf' : AnalyticAt ℂ f (a x) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [a.open_target.mem_nhds (a.map_source ha),
      (a.tendsto_symm ha).eventually hnear] with z hz hw
    have ha' : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) a.symm z :=
      (mdifferentiable_chart (I := 𝓘(ℂ,ℂ)) x).mdifferentiableAt_symm hz
    have hb' : MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) b (π (a.symm z)) :=
      (mdifferentiable_chart (I := 𝓘(ℂ,ℂ)) (π x)).mdifferentiableAt hw
    exact ((hb'.comp (a.symm z) (hπ _)).comp z ha').differentiableAt
  by_cases h : ∀ᶠ z in 𝓝 (a x), f z = f (a x)
  · left
    filter_upwards [a.open_source.mem_nhds ha, hnear, (a.continuousAt ha).eventually h]
      with y hy hy' he
    apply b.injOn hy' hb
    rw [hf] at he
    simpa only [f, Function.comp_apply, a.left_inv hy] using he
  right
  constructor
  · have hop := hf'.eventually_constant_or_nhds_le_map_nhds.resolve_left h
    rw [hf] at hop
    rw [← b.symm_map_nhds_eq hb]
    intro V hV
    change π ⁻¹' V ∈ 𝓝 x at hV
    change b.symm ⁻¹' V ∈ 𝓝 (b (π x))
    apply hop
    change f ⁻¹' (b.symm ⁻¹' V) ∈ 𝓝 (a x)
    have hv : ∀ᶠ z in 𝓝 (a x), π (a.symm z) ∈ V := (a.tendsto_symm ha) hV
    filter_upwards [hv, (a.tendsto_symm ha).eventually hnear]
      with z hz hw
    change b.symm (b (π (a.symm z))) ∈ V
    rw [b.left_inv hw]
    exact hz
  · have hconst : AnalyticAt ℂ (fun _ : ℂ => f (a x)) (a x) := analyticAt_const
    have hiso := eventually_nhdsWithin_iff.mp
      ((hf'.eventually_eq_or_eventually_ne hconst).resolve_left h)
    filter_upwards [a.open_source.mem_nhds ha, (a.continuousAt ha).eventually hiso]
      with y hy he
    intro hxy
    apply a.injOn hy ha
    by_contra hn
    apply he hn
    simp only [f, Function.comp_apply, a.left_inv hy, a.left_inv ha, hxy]

variable [T2Space S]

private theorem fiber_interior_clopen (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) (s : S) :
    IsClopen (interior (π ⁻¹' {s})) := by
  refine ⟨isOpen_compl_iff.mp ?_, isOpen_interior⟩
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  by_cases h : π x = s
  · have hn : ¬ (∀ᶠ y in 𝓝 x, π y = π x) := by
      intro hc
      apply hx
      apply mem_interior_iff_mem_nhds.mpr
      exact hc.mono fun _ hy => hy.trans h
    have hiso := ((curve_map_local hπ x).resolve_left hn).2
    filter_upwards [hiso] with y hy
    intro hmem
    have he : π y = s := interior_subset hmem
    exact hx ((hy (he.trans h.symm)) ▸ hmem)
  · have ho : IsOpen (π ⁻¹' {s})ᶜ :=
      (isClosed_singleton.preimage hπ.continuous).isOpen_compl
    exact mem_of_superset (ho.mem_nhds h) (fun _ hn hi => hn (interior_subset hi))

/-- A nonconstant holomorphic map on a connected Riemann surface is open
and its fibers are discrete, including the fibers of critical values. -/
theorem curve_map_open_discrete [ConnectedSpace M]
    (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) (hne : ∃ x y, π x ≠ π y) :
    IsOpenMap π ∧ ∀ s : S, IsDiscrete (π ⁻¹' {s}) := by
  have hlocal (x : M) :
      𝓝 (π x) ≤ map π (𝓝 x) ∧ ∀ᶠ y in 𝓝 x, π y = π x → y = x := by
    apply (curve_map_local hπ x).resolve_left
    intro hc
    have hx : x ∈ interior (π ⁻¹' {π x}) := mem_interior_iff_mem_nhds.mpr hc
    have hu := (fiber_interior_clopen hπ (π x)).eq_univ ⟨x,hx⟩
    have he (y : M) : π y = π x :=
      interior_subset (show y ∈ interior (π ⁻¹' {π x}) by rw [hu]; exact mem_univ _)
    obtain ⟨u,v,huv⟩ := hne
    exact huv ((he u).trans (he v).symm)
  refine ⟨isOpenMap_iff_nhds_le.mpr (fun x => (hlocal x).1), fun s => ?_⟩
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  change π x = s at hx
  obtain ⟨U,hU,ho,hxU⟩ := mem_nhds_iff.mp (hlocal x).2
  refine ⟨U,ho,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hxU,hx⟩)⟩
  rintro y ⟨hy,he⟩
  change π y = s at he
  exact hU hy (he.trans hx.symm)

/-- A nonconstant holomorphic map from a compact connected Riemann
surface to a connected Riemann surface is open, onto and finite-to-one. -/
theorem finite_curve_map [T2Space M] [CompactSpace M] [ConnectedSpace M] [ConnectedSpace S]
    (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) (hne : ∃ x y, π x ≠ π y) :
    IsOpenMap π ∧ Function.Surjective π ∧ ∀ s : S, (π ⁻¹' {s}).Finite := by
  obtain ⟨ho,hd⟩ := curve_map_open_discrete hπ hne
  have hc : IsClopen (range π) := ⟨(isCompact_range hπ.continuous).isClosed,ho.isOpen_range⟩
  exact ⟨ho,range_eq_univ.mp (hc.eq_univ (range_nonempty π)),fun s =>
    (isClosed_singleton.preimage hπ.continuous).isCompact.finite (hd s)⟩

end NonlinearBKNMorphism.Subexamples.MultiSection
