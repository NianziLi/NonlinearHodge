import ComplexFiberBundle.Topology.Surfaces.SurfaceTileBoundary
import ComplexFiberBundle.Topology.Surfaces.VerticalBoundaryCuts
import ComplexFiberBundle.Topology.Surfaces.SurfacePriorityPartition
import ComplexFiberBundle.Topology.Surfaces.SurfaceEdgeOverlap

noncomputable section
open Set Metric Filter
open scoped Manifold Topology
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {F : Set (Disk S)} {R : Set (PatchTile S)} {V E E' : Set S}
  {P Q : PatchTile S} {i j : Fin 4}

/-- Edges are actual subsets of the surface. An edge in two tile boundaries
has one name, independently of the orientations and speeds of traversal. -/
def PatchTile.edges (P : PatchTile S) (V : Set S) : Set (Set S) :=
  ⋃ i ∈ P.sides, subedges V (P.side i)

def allEdges (R : Set (PatchTile S)) (V : Set S) : Set (Set S) :=
  ⋃ P ∈ R, P.edges V

structure SideCuts (F : Set (Disk S)) (V : Set S) (f : ℝ → S) : Prop where
  start : f 0 ∈ V
  finish : f 1 ∈ V
  clean : ∀ e ∈ subedges V f, e \ V ⊆ skeleton F ∨ Disjoint (e \ V) (skeleton F)

structure VertexCuts (F : Set (Disk S)) (R : Set (PatchTile S)) (V : Set S) : Prop where
  finite : V.Finite
  marks_in : marks F ⊆ V
  sides : ∀ P ∈ R, ∀ i ∈ P.sides, SideCuts F V (P.side i)

variable [T2Space S]

lemma PatchTile.Good.side_frontier (h : P.Good F) (hi : i ∈ P.sides) :
    P.side i '' Icc 0 1 ⊆ frontier P.area := by
  rw [h.frontier_eq]
  exact fun _ hx => mem_biUnion hi hx

lemma PatchTile.Good.edge_frontier (h : P.Good F) (he : E ∈ P.edges V) :
    E ⊆ frontier P.area := by
  obtain ⟨i,hi,a,b,hg,rfl⟩ := mem_iUnion₂.mp he
  exact (image_mono hg.within_side).trans (h.side_frontier hi)

theorem enough_side_cuts [IsManifold 𝓘(ℂ,ℂ) ⊤ S] (hF : General F)
    (h : P.Good F) (hi : i ∈ P.sides) :
    ∃ W : Set S, W.Finite ∧ ∀ V : Set S, W ⊆ V → SideCuts F V (P.side i) := by
  let f := P.side i
  have hu : ∃ C : Set ℝ, C.Finite ∧
      ∀ a b, Icc a b ⊆ Icc (0:ℝ) 1 → Disjoint (Ioo a b) C →
        ((∀ s ∈ Ioo a b, f s ∈ skeleton F) ∨ (∀ s ∈ Ioo a b, f s ∉ skeleton F)) := by
    rcases h.side_type i with hs|hs
    · exact ⟨∅,finite_empty,fun _ _ hu _ => Or.inl fun _ ht => hs (hu (Ioo_subset_Icc_self ht))⟩
    refine disk_verticalCuts hF h.mem (h.side_continuous i) (h.side_inj hi) ?_ hs
    intro t ht
    exact h.in_chart (h.compact.isClosed.frontier_subset
      (h.side_frontier hi (mem_image_of_mem _ ht)))
  obtain ⟨C,hC,hc⟩ := hu
  let A := insert (0:ℝ) (insert 1 C)
  refine ⟨f '' A,((hC.insert 1).insert 0).image _,fun V hv =>
    ⟨hv ⟨0,Or.inl rfl,rfl⟩,hv ⟨1,Or.inr (Or.inl rfl),rfl⟩,?_⟩⟩
  rintro _ ⟨a,b,hg,rfl⟩
  have hd : Disjoint (Ioo a b) C := by
    refine disjoint_left.mpr fun s hs hs' => ?_
    have hs₁ : s ∈ edgeCuts V (P.side i) :=
      ⟨hg.within_side (Ioo_subset_Icc_self hs),hv ⟨s,Or.inr (Or.inr hs'),rfl⟩⟩
    exact (hg.clean s hs₁).elim (not_le.mpr hs.1) (not_le.mpr hs.2)
  rw [hg.subedge_inner]
  rcases hc a b hg.within_side hd with hu|hu
  · left
    rintro _ ⟨s,hs,rfl⟩
    exact hu s hs
  · right
    apply disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩
    exact hu s hs

theorem vertexCuts_exist [IsManifold 𝓘(ℂ,ℂ) ⊤ S]
    (hF : General F) (h : Partition F R) : ∃ V : Set S, VertexCuts F R V := by
  let I := Σ P : R, ↥(P.val.sides)
  have := h.finite.to_subtype
  have ht (a : I) := enough_side_cuts hF (h.good a.1.val a.1.property) a.2.property
  choose W hf hw using ht
  refine ⟨marks F ∪ ⋃ a, W a, (marks_suitable hF).finite.union (finite_iUnion hf),
    subset_union_left,?_⟩
  intro P hp i hi
  exact hw ⟨⟨P,hp⟩,⟨i,hi⟩⟩ _ ((subset_iUnion W _).trans subset_union_right)

namespace VertexCuts

omit [T2Space S] in
lemma finite_edges (v : VertexCuts F R V) (h : Partition F R) :
    (allEdges R V).Finite :=
  h.finite.biUnion fun P hp => (Set.toFinite P.sides).biUnion fun _ hi =>
    subedges_finite v.finite ((h.good P hp).side_inj hi)

lemma cover (v : VertexCuts F R V) (h : Partition F R) (hp : P ∈ R) :
    frontier P.area = ⋃ E ∈ P.edges V, E := by
  have g := h.good P hp
  ext x
  constructor
  · intro hx
    rw [g.frontier_eq] at hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    have k := v.sides P hp i hi
    rw [subedges_cover v.finite (g.side_inj hi) k.start k.finish] at hx
    obtain ⟨E,he,hx⟩ := mem_iUnion₂.mp hx
    exact mem_biUnion (show E ∈ P.edges V from mem_biUnion hi he) hx
  · intro hx
    obtain ⟨E,he,hx⟩ := mem_iUnion₂.mp hx
    exact g.edge_frontier he hx

end VertexCuts

omit [T2Space S] in
lemma Partition.valid_edge (h : Partition F R) (he : E ∈ allEdges R V) :
    SurfaceEdge V E := by
  obtain ⟨P,hp,he⟩ := mem_iUnion₂.mp he
  obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp he
  exact subedges_valid ((h.good P hp).side_continuous i) ((h.good P hp).side_inj hi) he

omit [T2Space S] in
lemma PatchTile.Good.const_re (g : P.Good F) (he : E ∈ P.edges V)
    {x : S} (hx : x ∈ E) (hn : x ∉ skeleton F) :
    ∀ y ∈ E, (P.disk.coord y).re = (P.disk.coord x).re := by
  obtain ⟨i,_,a,b,hg,rfl⟩ := mem_iUnion₂.mp he
  obtain ⟨s,hs,rfl⟩ := hx
  rcases g.side_type i with hm|hr
  · exact (hn (hm (hg.within_side hs))).elim
  · rintro _ ⟨t,ht,rfl⟩
    exact (hr t (hg.within_side ht)).trans (hr s (hg.within_side hs)).symm

omit [T2Space S] in
lemma VertexCuts.on_skeleton (v : VertexCuts F R V) (hp : P ∈ R) (he : E ∈ P.edges V)
    {x : S} (hx : x ∈ E \ V) (hs : x ∈ skeleton F) : E \ V ⊆ skeleton F := by
  obtain ⟨i,hi,ht⟩ := mem_iUnion₂.mp he
  exact ((v.sides P hp i hi).clean E ht).resolve_right (fun h => disjoint_left.mp h hx hs)

/-- The synchronized edges cannot meet at a nonvertex unless the entire
closed edge agrees on the two sides. -/
theorem VertexCuts.agree (v : VertexCuts F R V) (hF : General F) (h : Partition F R)
    (ho : Prioritized F R) (he : E ∈ allEdges R V) (he' : E' ∈ allEdges R V)
    {x : S} (hx : x ∈ E \ V) (hy : x ∈ E') : E = E' := by
  have a := h.valid_edge he
  have b := h.valid_edge he'
  obtain ⟨P,hp,he⟩ := mem_iUnion₂.mp he
  obtain ⟨Q,hq,he'⟩ := mem_iUnion₂.mp he'
  by_cases hs : x ∈ skeleton F
  · exact a.eq_in_skeleton hF v.marks_in b (v.on_skeleton hp he hx hs)
      (v.on_skeleton hq he' ⟨hy,hx.2⟩ hs) hx ⟨hy,hx.2⟩
  have p := h.good P hp
  have q := h.good Q hq
  have pe := (p.edge_frontier he).trans p.compact.isClosed.frontier_subset
  have qe := (q.edge_frontier he').trans q.compact.isClosed.frontier_subset
  have eq := ho.same_disk h hp hq (pe hx.1) (qe hy) hs
  refine a.eq_in_vertical b (pe.trans p.in_chart) ?_ hx hy (p.const_re he hx.1 hs) ?_
  · rw [eq]
    exact qe.trans q.in_chart
  · rw [eq]
    exact q.const_re he' hy hs

theorem VertexCuts.on_boundary_iff (v : VertexCuts F R V) (hF : General F) (h : Partition F R)
    (ho : Prioritized F R) (he : E ∈ allEdges R V) (hp : P ∈ R)
    {x : S} (hx : x ∈ E \ V) : x ∈ frontier P.area ↔ E ∈ P.edges V := by
  constructor
  · intro hy
    rw [v.cover h hp] at hy
    obtain ⟨A,ha,hy⟩ := mem_iUnion₂.mp hy
    have he' : A ∈ allEdges R V := mem_biUnion hp ha
    exact (v.agree hF h ho he he' hx hy).symm ▸ ha
  · exact fun hm => (h.good P hp).edge_frontier hm hx.1

omit [T2Space S] in
/-- The occurrence of a geometric edge in an oriented tile boundary has a
unique side index and parameter interval. -/
theorem PatchTile.Good.unique_occurrence (g : P.Good F)
    {a b c d : ℝ} (hi : i ∈ P.sides) (hj : j ∈ P.sides)
    (h₁ : Gap (edgeCuts V (P.side i)) a b) (h₂ : Gap (edgeCuts V (P.side j)) c d)
    (he : P.side i '' Icc a b = P.side j '' Icc c d) :
    i = j ∧ a = c ∧ b = d := by
  have hi' : i = j := by
    by_contra hn
    obtain ⟨t,ht⟩ := nonempty_Ioo.mpr h₁.lt
    have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨h₁.left.1.1.trans_lt ht.1,ht.2.trans_le h₁.right.1.2⟩
    apply disjoint_left.mp (g.side_disjoint hi hn) (mem_image_of_mem _ ht')
    apply image_mono h₂.within_side
    rw [← he]
    exact mem_image_of_mem _ (Ioo_subset_Icc_self ht)
  subst j
  exact ⟨rfl,subedges_parameter_unique (g.side_inj hi) h₁ h₂ he⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
