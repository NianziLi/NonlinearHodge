import ComplexFiberBundle.Topology.Surfaces.SurfaceBoundaryIntervals

noncomputable section
open Set Metric Filter
open scoped Manifold Topology
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]
  {F : Set (Disk S)} {R : Set (PatchTile S)} {V E E' : Set S}

theorem Arc.chart (p : Arc F V) (h : Suitable F V) :
    ∃ g : S → ℝ, ContinuousOn g p.closedArc ∧ InjOn g p.closedArc := by
  classical
  let e := (p.value_embedding h).isEmbedding.toHomeomorph
  let g : S → ℝ := fun s => if k : s ∈ range p.value then (e.symm ⟨s,k⟩).val else 0
  rw [← p.range_value]
  refine ⟨g,continuousOn_iff_continuous_domRestrict.mpr ?_,?_⟩
  · have he : (range p.value).domRestrict g = fun s => (e.symm s).val := by
      ext s
      exact dite_eq_left s.property
    rw [he]
    exact continuous_subtype_val.comp e.symm.continuous
  · intro x hx y hy he
    simp only [g,dite_eq_left hx,dite_eq_left hy] at he
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext he))

lemma Arc.closed (p : Arc F V) : IsClosed p.closedArc := by
  rw [← p.range_value]
  exact (isCompact_range p.value_continuous).isClosed

theorem connected_in_skeleton (hf : F.Finite) (h : Suitable F V)
    {U : Set S} (hu : IsPreconnected U) (hs : U ⊆ skeleton F)
    (hd : Disjoint U V) (p : Arc F V) {x : S} (hx : x ∈ U) (hp : x ∈ p.closedArc) :
    U ⊆ p.closedArc := by
  have := arcs_finite hf h.finite
  let B : Set (Arc F V) := {q | p ≠ q}
  let T := ⋃ q ∈ B, q.closedArc
  have ht : IsClosed T := (Set.toFinite B).isClosed_biUnion fun q _ => q.closed
  have hc : U ⊆ p.closedArc ∪ T := by
    intro y hy
    obtain ⟨q,hq⟩ := mem_iUnion.mp (show y ∈ ⋃ q : Arc F V, q.closedArc by
      rw [← arcs_cover h]
      exact hs hy)
    by_cases he : p = q
    · exact Or.inl (he ▸ hq)
    · exact Or.inr (mem_biUnion (show q ∈ B from he) hq)
  intro y hy
  by_contra hn
  have h₁ : y ∈ T := (hc hy).resolve_left hn
  obtain ⟨z,hz,hp',hz'⟩ := isPreconnected_closed_iff.mp hu _ _ p.closed ht hc
    ⟨x,hx,hp⟩ ⟨y,hy,h₁⟩
  obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp hz'
  exact disjoint_left.mp hd hz (p.arcs_meet h q hq ⟨hp',hzq⟩)

theorem SurfaceEdge.eq_in_skeleton (hF : General F) (hm : marks F ⊆ V)
    (h : SurfaceEdge V E) (k : SurfaceEdge V E') (hs : E \ V ⊆ skeleton F)
    (ht : E' \ V ⊆ skeleton F) {x : S} (hx : x ∈ E \ V) (hy : x ∈ E' \ V) : E = E' := by
  have ha := marks_suitable hF
  obtain ⟨p,hp⟩ := mem_iUnion.mp (show x ∈ ⋃ p : Arc F (marks F), p.closedArc by
    rw [← arcs_cover ha]
    exact hs hx)
  have hd : E ⊆ p.closedArc := by
    rw [← h.closure_eq]
    exact closure_minimal (connected_in_skeleton hF.finite ha h.connected hs
      (disjoint_left.mpr fun _ hz hz' => hz.2 (hm hz')) p hx hp) p.closed
  have hd' : E' ⊆ p.closedArc := by
    rw [← k.closure_eq]
    exact closure_minimal (connected_in_skeleton hF.finite ha k.connected ht
      (disjoint_left.mpr fun _ hz hz' => hz.2 (hm hz')) p hy hp) p.closed
  obtain ⟨g,hg,hi⟩ := p.chart ha
  exact h.eq_of_coord k hx hy.1 hd hd' hg hi

omit [T2Space S] in
lemma SurfaceEdge.eq_in_vertical {A : Disk S}
    (h : SurfaceEdge V E) (k : SurfaceEdge V E') (he : E ⊆ A.carrier)
    (he' : E' ⊆ A.carrier) {x : S} (hx : x ∈ E \ V) (hy : x ∈ E')
    (hr : ∀ y ∈ E, (A.coord y).re = (A.coord x).re)
    (hr' : ∀ y ∈ E', (A.coord y).re = (A.coord x).re) : E = E' := by
  have hs : E ∪ E' ⊆ A.coord.source := fun y hy => (union_subset he he' hy).1
  have hf (y : S) (hy : y ∈ E ∪ E') : (A.coord y).re = (A.coord x).re :=
    hy.elim (hr y) (hr' y)
  refine h.eq_of_coord k hx hy (subset_union_left (s := E) (t := E'))
    subset_union_right ((Complex.continuous_im.comp_continuousOn A.coord.continuousOn).mono hs) ?_
  intro y hy z hz e
  exact A.coord.injOn (hs hy) (hs hz) (Complex.ext ((hf y hy).trans (hf z hz).symm) e)

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
