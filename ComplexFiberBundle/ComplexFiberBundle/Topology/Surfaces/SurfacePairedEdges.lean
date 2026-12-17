import ComplexFiberBundle.Topology.Surfaces.SameDiskNeighborhood
import ComplexFiberBundle.Topology.Surfaces.SurfaceVertexCuts

noncomputable section
open Set Metric Filter
open scoped Manifold Topology
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {F : Set (Disk S)} {R : Set (PatchTile S)} {V E E' : Set S}
  {P Q T : PatchTile S} {x : S}

variable [T2Space S]

omit [T2Space S] in
theorem Partition.frontier_meet (h : Partition F R) (hp : P ∈ R)
    (hq : Q ∈ R) (hn : P ≠ Q) (hx : x ∈ P.area) (hy : x ∈ Q.area) :
    x ∈ frontier P.area := by
  refine ⟨subset_closure hx,?_⟩
  rw [(h.good P hp).interior_eq]
  exact fun hm => disjoint_left.mp (h.separate P hp Q hq hn) hm hy

theorem Partition.other_tile (h : Partition F R) (hp : P ∈ R) (hx : x ∈ frontier P.area) :
    ∃ Q ∈ R, Q ≠ P ∧ x ∈ frontier Q.area := by
  let U := ⋃ Q ∈ R \ {P}, Q.area
  have hc : IsClosed U := h.finite.sdiff.isClosed_biUnion fun Q hq =>
    (h.good Q hq.1).compact.isClosed
  have hs : Uᶜ ⊆ P.area := by
    intro y hy
    obtain ⟨Q,hq,hz⟩ := h.cover y
    by_cases he : Q = P
    · exact he ▸ hz
    exact (hy (mem_biUnion (show Q ∈ R \ {P} from ⟨hq,he⟩) hz)).elim
  have hu : x ∈ U := by
    by_contra hn
    exact hx.2 (interior_maximal hs hc.isOpen_compl hn)
  obtain ⟨Q,⟨hq,hn⟩,hx'⟩ := mem_iUnion₂.mp hu
  exact ⟨Q,hq,hn,h.frontier_meet hq hp hn hx' ((h.good P hp).compact.isClosed.frontier_subset hx)⟩

theorem Partition.no_third (h : Partition F R) (hp : P ∈ R) (hq : Q ∈ R)
    (ht : T ∈ R) (hx : x ∈ T.area) (hu : P.area ∪ Q.area ∈ 𝓝 x) : T = P ∨ T = Q := by
  by_contra! hh
  have hs : T.heart ⊆ (interior (P.area ∪ Q.area))ᶜ := by
    intro y hy hz
    rcases interior_subset hz with hy'|hy'
    · exact disjoint_left.mp (h.separate T ht P hp hh.1) hy hy'
    · exact disjoint_left.mp (h.separate T ht Q hq hh.2) hy hy'
  rw [← (h.good T ht).closure_eq] at hx
  exact closure_minimal hs isOpen_interior.isClosed_compl hx (mem_interior_iff_mem_nhds.mpr hu)

omit [T2Space S] in
lemma edge_as_side (he : E ∈ P.edges V) (hx : x ∈ E \ V) :
    ∃ i ∈ P.sides, x ∈ P.side i '' Ioo 0 1 ∧ E ⊆ P.side i '' Icc 0 1 ∧
      ∃ a b, Icc a b ⊆ Icc (0:ℝ) 1 ∧ x ∈ P.side i '' Ioo a b ∧ P.side i '' Icc a b = E := by
  obtain ⟨i,hi,a,b,hg,rfl⟩ := mem_iUnion₂.mp he
  rw [hg.subedge_inner] at hx
  refine ⟨i,hi,?_,image_mono hg.within_side,a,b,hg.within_side,hx,rfl⟩
  obtain ⟨t,ht,rfl⟩ := hx
  exact ⟨t,⟨hg.left.1.1.trans_lt ht.1,ht.2.trans_le hg.right.1.2⟩,rfl⟩

/-- Each edge occurs on precisely two distinct tiles. The two tiles jointly
cover a neighborhood of every nonvertex of the edge. -/
def Paired (R : Set (PatchTile S)) (V E : Set S) : Prop :=
  ∃ P ∈ R, ∃ Q ∈ R, P ≠ Q ∧ (∀ T ∈ R, E ∈ T.edges V ↔ T = P ∨ T = Q) ∧
    (∀ x ∈ E \ V, P.area ∪ Q.area ∈ 𝓝 x)

theorem VertexCuts.paired (v : VertexCuts F R V) (hF : General F) (h : Partition F R)
    (ho : Prioritized F R) (he : E ∈ allEdges R V) : Paired R V E := by
  obtain ⟨P,hp,hep⟩ := mem_iUnion₂.mp he
  obtain ⟨x,hx⟩ := (h.valid_edge he).nonempty
  have hx' := (h.good P hp).edge_frontier hep hx.1
  obtain ⟨Q,hq,hn,hy⟩ := h.other_tile hp hx'
  have heq := (v.on_boundary_iff hF h ho he hq hx).mp hy
  have hu (z : S) (hz : z ∈ E \ V) : P.area ∪ Q.area ∈ 𝓝 z := by
    obtain ⟨i,hi,h₁,h₂,_⟩ := edge_as_side hep hz
    obtain ⟨j,hj,k₁,_,a,b,h₃,k₂,r⟩ := edge_as_side heq hz
    exact sideNeighborhood h hp hq hn.symm hi hj h₁ k₁ ⟨a,b,h₃,k₂,r.subset.trans h₂⟩
  refine ⟨P,hp,Q,hq,hn.symm,?_,hu⟩
  intro T ht
  constructor
  · intro he'
    have g := h.good T ht
    exact h.no_third hp hq ht (g.compact.isClosed.frontier_subset
      (g.edge_frontier he' hx.1)) (hu x hx)
  · rintro (rfl|rfl)
    · exact hep
    · exact heq

/-- The auxiliary cut set may contain marks on unused pieces of the original
coordinate circles. Only cut points on tile boundaries are graph vertices. -/
def graphVertices (R : Set (PatchTile S)) (V : Set S) : Set S :=
  V ∩ ⋃ E ∈ allEdges R V, E

omit [T2Space S] in
theorem graphVertices_remove (he : E ∈ allEdges R V) :
    E \ graphVertices R V = E \ V := by
  ext x
  exact ⟨fun hx => ⟨hx.1,fun hv => hx.2 ⟨hv,mem_biUnion he hx.1⟩⟩,
    fun hx => ⟨hx.1,fun hv => hx.2 hv.1⟩⟩

omit [T2Space S] in
theorem Partition.edge_graph (h : Partition F R) (he : E ∈ allEdges R V) :
    SurfaceEdge (graphVertices R V) E := by
  obtain ⟨f,a,b,hab,hc,hi,ee,ei,ha,hb⟩ := h.valid_edge he
  refine ⟨f,a,b,hab,hc,hi,ee,(graphVertices_remove he).trans ei,
    ⟨ha,mem_biUnion he ?_⟩,⟨hb,mem_biUnion he ?_⟩⟩
  · rw [ee]
    exact mem_image_of_mem _ (left_mem_Icc.mpr hab.le)
  · rw [ee]
    exact mem_image_of_mem _ (right_mem_Icc.mpr hab.le)

/-- The tiling with its synchronized edge set. The full finite cut set is
retained to recover the parameter intervals on every oriented side. -/
structure EdgePartition (F : Set (Disk S)) (R : Set (PatchTile S)) (V : Set S) : Prop where
  general : General F
  cover : ∀ x : S, ∃ A ∈ F, x ∈ A.core
  partition : Partition F R
  priority : Prioritized F R
  cuts : VertexCuts F R V
  finite : (allEdges R V).Finite
  vertices : (graphVertices R V).Finite
  arcs : ∀ E ∈ allEdges R V, SurfaceEdge (graphVertices R V) E
  boundaries : ∀ P ∈ R, frontier P.area = ⋃ E ∈ P.edges V, E
  meet : ∀ E ∈ allEdges R V, ∀ E' ∈ allEdges R V, E ≠ E' → E ∩ E' ⊆ graphVertices R V
  paired : ∀ E ∈ allEdges R V, Paired R V E

theorem EdgePartition.of_priority [IsManifold 𝓘(ℂ,ℂ) ⊤ S] (hF : General F)
    (hc : ∀ x : S, ∃ A ∈ F, x ∈ A.core) (h : Partition F R) (ho : Prioritized F R) :
    ∃ V : Set S, EdgePartition F R V := by
  obtain ⟨V,v⟩ := vertexCuts_exist hF h
  refine ⟨V,hF,hc,h,ho,v,v.finite_edges h,v.finite.inter_of_left _,fun _ => h.edge_graph,
    fun _ => v.cover h,?_,fun _ he => v.paired hF h ho he⟩
  rintro E he E' he' hn x ⟨hx,hy⟩
  refine ⟨?_,mem_biUnion he hx⟩
  by_contra hv
  exact hn (v.agree hF h ho he he' ⟨hx,hv⟩ hy)

theorem finiteEdgePartition [IsManifold 𝓘(ℂ,ℂ) ⊤ S] [CompactSpace S] :
    ∃ (F : Set (Disk S)) (R : Set (PatchTile S)) (V : Set S), EdgePartition F R V := by
  obtain ⟨F,hF,hc,_⟩ := finiteDiskCover (S := S)
  obtain ⟨R,h,ho⟩ := priority_of_cover hF hc
  exact ⟨F,R,EdgePartition.of_priority hF hc h ho⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
