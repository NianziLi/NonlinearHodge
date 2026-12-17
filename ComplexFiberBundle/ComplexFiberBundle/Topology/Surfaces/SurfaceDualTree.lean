import ComplexFiberBundle.Topology.Surfaces.SurfaceEdgeQuotient

noncomputable section
open Set Metric Filter
open scoped Manifold Topology
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {F : Set (Disk S)} {R U : Set (PatchTile S)} {V E : Set S}
  {P Q T o : PatchTile S} {B : Set (Set S)}

/-- A tree is built from a prescribed root by attaching one new tile at a
time across a single previously unselected edge. Tile and edge sets are
both retained as indices to support induction when sewing disks. -/
inductive DualTree (R : Set (PatchTile S)) (V : Set S) (o : PatchTile S) :
    Set (PatchTile S) → Set (Set S) → Prop
  | start (ho : o ∈ R) : DualTree R V o {o} ∅
  | graft {U : Set (PatchTile S)} {B : Set (Set S)} {P Q : PatchTile S} {E : Set S} (tr : DualTree R V o U B)
      (hp : P ∈ U) (hq : Q ∈ R) (hn : Q ∉ U)
      (he : E ∈ P.edges V) (he' : E ∈ Q.edges V) (hf : E ∉ B) :
      DualTree R V o (insert Q U) (insert E B)

namespace DualTree

lemma sub (t : DualTree R V o U B) : U ⊆ R := by
  induction t with
  | start ho => exact singleton_subset_iff.mpr ho
  | graft _ _ hq _ _ _ _ ih => exact insert_subset hq ih

lemma root (t : DualTree R V o U B) : o ∈ U := by
  induction t with
  | start => exact rfl
  | graft _ _ _ _ _ _ _ ih => exact Or.inr ih

lemma selected (t : DualTree R V o U B) (he : E ∈ B) :
    ∃ P ∈ U, ∃ Q ∈ U, P ≠ Q ∧ E ∈ P.edges V ∧ E ∈ Q.edges V := by
  induction t with
  | start => exact (notMem_empty _ he).elim
  | @graft U B P Q E' _ hp _ hn h₁ h₂ _ ih =>
    rcases he with rfl|he
    · exact ⟨P,Or.inr hp,Q,Or.inl rfl,fun e => hn (e ▸ hp),h₁,h₂⟩
    · obtain ⟨A,ha,B,hb,h⟩ := ih he
      exact ⟨A,Or.inr ha,B,Or.inr hb,h⟩

lemma count (t : DualTree R V o U B) : U.Finite ∧ B.Finite ∧ B.ncard + 1 = U.ncard := by
  induction t with
  | start => exact ⟨finite_singleton _,finite_empty,by simp⟩
  | graft _ _ _ hn _ _ hf ih =>
    obtain ⟨hu,hb,he⟩ := ih
    exact ⟨hu.insert _,hb.insert _,by
      rw [ncard_insert_of_notMem hf hb,ncard_insert_of_notMem hn hu,he]⟩

end DualTree

lemma paired_third (h : Paired R V E) (hp : P ∈ R) (hq : Q ∈ R) (ht : T ∈ R)
    (hn : P ≠ Q) (he : E ∈ P.edges V) (he' : E ∈ Q.edges V) (ht' : E ∈ T.edges V) :
    T = P ∨ T = Q := by
  obtain ⟨A,_,B,_,_,hm,_⟩ := h
  rcases (hm P hp).mp he with rfl|rfl <;> rcases (hm Q hq).mp he' with rfl|rfl
  · exact (hn rfl).elim
  · exact (hm T ht).mp ht'
  · exact ((hm T ht).mp ht').symm
  · exact (hn rfl).elim

variable [T2Space S]

omit [T2Space S] in
lemma DualTree.all_incident (t : DualTree R V o U B) (h : EdgePartition F R V) (he : E ∈ B)
    (ht : T ∈ R) (he' : E ∈ T.edges V) : T ∈ U := by
  obtain ⟨P,hp,Q,hq,hn,hp',hq'⟩ := t.selected he
  have hm : E ∈ allEdges R V := mem_biUnion ht he'
  rcases paired_third (h.paired _ hm) (t.sub hp) (t.sub hq) ht hn hp' hq' he' with rfl|rfl
  · exact hp
  · exact hq

theorem EdgePartition.crossing [PreconnectedSpace S] (h : EdgePartition F R V)
    (hs : U ⊆ R) (hu : U.Nonempty) (hn : U ≠ R) :
    ∃ P ∈ U, ∃ Q ∈ R, Q ∉ U ∧ ∃ E ∈ P.edges V, E ∈ Q.edges V := by
  obtain ⟨A,ha⟩ := hu
  obtain ⟨D,hd,hn'⟩ := not_subset.mp (show ¬ R ⊆ U by exact fun he => hn (Subset.antisymm hs he))
  have hm (P : PatchTile S) (hp : P ∈ R) : P.area.Nonempty := by
    obtain ⟨e,_⟩ := (h.partition.good P hp).disk
    let x := e.symm ⟨0,mem_closedBall_self zero_le_one⟩
    exact ⟨x.val,x.property⟩
  let K := ⋃ P ∈ U, P.area
  let L := ⋃ Q ∈ R \ U, Q.area
  have hf : IsClosed K := (h.partition.finite.subset hs).isClosed_biUnion
    fun P hp => (h.partition.good P (hs hp)).compact.isClosed
  have hg : IsClosed L := h.partition.finite.sdiff.isClosed_biUnion
    fun Q hq => (h.partition.good Q hq.1).compact.isClosed
  have hc : (univ : Set S) ⊆ K ∪ L := by
    intro x _
    obtain ⟨P,hp,hx⟩ := h.partition.cover x
    by_cases he : P ∈ U
    · exact Or.inl (mem_biUnion he hx)
    · exact Or.inr (mem_biUnion (show P ∈ R \ U from ⟨hp,he⟩) hx)
  obtain ⟨x,hx⟩ := hm A (hs ha)
  obtain ⟨y,hy⟩ := hm D hd
  obtain ⟨z,_,hz,hz'⟩ := isPreconnected_closed_iff.mp isPreconnected_univ K L hf hg hc
    ⟨x,mem_univ _,mem_biUnion ha hx⟩
    ⟨y,mem_univ _,mem_biUnion (show D ∈ R \ U from ⟨hd,hn'⟩) hy⟩
  obtain ⟨P,hp,he⟩ := mem_iUnion₂.mp hz
  obtain ⟨Q,⟨hq,hq'⟩,he'⟩ := mem_iUnion₂.mp hz'
  by_contra hno
  apply hq'
  refine h.incidence_connected (hs hp) hq he he' (· ∈ U) ?_ hp
  intro a _ b hb _ E ha' hb' _ hu
  by_contra hn
  exact hno ⟨a,hu,b,hb,hn,E,ha',hb'⟩

theorem DualTree.extend [PreconnectedSpace S] {U : Set (PatchTile S)} {B : Set (Set S)} (t : DualTree R V o U B)
    (h : EdgePartition F R V) : ∃ A, DualTree R V o R A := by
  by_cases e : U = R
  · subst U
    exact ⟨B,t⟩
  obtain ⟨P,hp,Q,hq,hn,E,he,he'⟩ := h.crossing t.sub ⟨o,t.root⟩ e
  have hf : E ∉ B := fun hE => hn (t.all_incident h hE hq he')
  exact (t.graft hp hq hn he he' hf).extend h
termination_by (R \ U).ncard
decreasing_by
  apply ncard_lt_ncard _ h.partition.finite.sdiff
  exact ⟨sdiff_subset_sdiff_right (subset_insert _ _),
    fun he => (he (show Q ∈ R \ U from ⟨hq,hn⟩)).2 (Or.inl rfl)⟩

theorem EdgePartition.spanningTree [PreconnectedSpace S] (h : EdgePartition F R V) (ho : o ∈ R) :
    ∃ B, DualTree R V o R B ∧ B.Finite ∧ B.ncard + 1 = R.ncard := by
  obtain ⟨B,t⟩ := (DualTree.start (V := V) ho).extend h
  exact ⟨B,t,t.count.2⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
