import ComplexFiberBundle.Topology.Surfaces.SurfaceTreeSeam
import ComplexFiberBundle.Topology.Surfaces.SurfaceTreeQuotient
import ComplexFiberBundle.Topology.Surfaces.DiskArcSewing

noncomputable section
open Set Metric Filter
open scoped Manifold Topology
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {F : Set (Disk S)} {R U : Set (PatchTile S)} {V E : Set S}
  {P Q T o : PatchTile S} {B : Set (Set S)}
variable [T2Space S]

/-- Sew precisely the edges of a rooted subtree. The two disk copies are
glued with the same parameter on their shared edge, independently of the
original traversal directions on the two tile boundaries. -/
theorem DualTree.sew (tr : DualTree R V o U B) (h : EdgePartition F R V) :
    ∃ f : TilePoints R → RoundDisk, Sewn V U B f := by
  induction tr with
  | start ho => exact h.partition.singleton_sewn ho V
  | @graft U B P Q E tr hp hq hn he he' hf ih =>
    obtain ⟨f,j⟩ := ih
    obtain ⟨g,k⟩ := h.partition.singleton_sewn hq V
    have p := h.partition.good P (tr.sub hp)
    have q := h.partition.good Q hq
    have hs := (p.edge_frontier he).trans p.compact.isClosed.frontier_subset
    have ht := (q.edge_frontier he').trans q.compact.isClosed.frontier_subset
    have hm : E ∈ allEdges R V := mem_biUnion hq he'
    obtain ⟨a⟩ := (h.partition.valid_edge hm).run_exists
    let α := f ∘ a.lift (tr.sub hp) hs
    let β := g ∘ a.lift hq ht
    have ca : ∀ t, (α t).val ∈ sphere (0:ℂ) 1 :=
      fun t => j.edge_rim h tr hp he hf ⟨a.run t,hs (a.mem t)⟩ (a.mem t)
    have cb : ∀ t, (β t).val ∈ sphere (0:ℂ) 1 :=
      fun t => k.edge_rim h (DualTree.start hq) rfl he' (notMem_empty E)
        ⟨a.run t,ht (a.mem t)⟩ (a.mem t)
    obtain ⟨l,r,cl,cr,il,ir,hlr,hg,hl,hr⟩ := sewDiskArcs α β
      (j.continuous.comp (a.continuous_lift (tr.sub hp) hs))
      (k.continuous.comp (a.continuous_lift hq ht))
      (j.along_injective a (tr.sub hp) hp hs)
      (k.along_injective a hq rfl ht) ca cb
    have m : Seam α β l r := ⟨cl,cr,il,ir,hlr,hg,hl,hr⟩
    exact ⟨_,Sewn.adjoin h tr j k hp hq hn he he' a hs ht m⟩

/-- A single disk with its remaining edge identifications, prior to
choosing a linear or cyclic presentation of the boundary. -/
structure OneDisk (R : Set (PatchTile S)) (V : Set S) (o : PatchTile S)
    (B : Set (Set S)) (f : TilePoints R → RoundDisk) : Prop where
  tree : DualTree R V o R B
  count : B.Finite ∧ B.ncard + 1 = R.ncard
  sewn : Sewn V R B f
  disk : ∃ e : StitchedDisk R V B ≃ₜ RoundDisk, ∀ p, e (embedStitched V B p) = f p
  rim : cutBoundary V B f = sphere (0:ℂ) 1
  unique : ∀ p q, (f p).val ∈ sphere (0:ℂ) 1 → tilePoint p ∉ V → f p = f q → p = q
  surface : ∃ e : RemainingQuotient V B f ≃ₜ S,
    ∀ p, e (finishSewing V B f (f p)) = tilePoint p

theorem EdgePartition.single_disk [PreconnectedSpace S] (h : EdgePartition F R V) (ho : o ∈ R) :
    ∃ (B : Set (Set S)) (f : TilePoints R → RoundDisk), OneDisk R V o B f := by
  obtain ⟨B,t,hb⟩ := h.spanningTree ho
  obtain ⟨f,j⟩ := t.sew h
  exact ⟨B,f,t,hb,j,j.disk_homeomorph h.partition,j.boundary_eq h t,
    fun _ _ => j.boundary_unique,j.recover h⟩

theorem connectedSurfaceDisk [IsManifold 𝓘(ℂ,ℂ) ⊤ S] [ConnectedSpace S] [CompactSpace S] :
    ∃ (F : Set (Disk S)) (R : Set (PatchTile S)) (V : Set S), EdgePartition F R V ∧
      ∃ o ∈ R, ∃ (B : Set (Set S)) (f : TilePoints R → RoundDisk), OneDisk R V o B f := by
  obtain ⟨F,R,V,h⟩ := finiteEdgePartition (S := S)
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨o,ho,_⟩ := h.partition.cover x
  exact ⟨F,R,V,h,o,ho,h.single_disk ho⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
