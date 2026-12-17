import ComplexFiberBundle.Topology.Surfaces.SurfaceFiniteDiskPartition

noncomputable section
open Set Metric Filter
open scoped Manifold Topology
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {F : Set (Disk S)} {R : Set (PatchTile S)} {V : Set S}

/-- Retaining the order used in discarding overlapping tiles identifies
the chart uniquely away from the coordinate circles. -/
def Prioritized (F : Set (Disk S)) (R : Set (PatchTile S)) : Prop :=
  ∀ P ∈ R, ∀ A ∈ F, WellOrderingRel A P.disk → P.heart ⊆ A.carrierᶜ

variable [T2Space S]

lemma Prioritized.on_rim (hp : Prioritized F R) (h : Partition F R)
    {P : PatchTile S} (hP : P ∈ R) {A : Disk S} (ha : A ∈ F)
    (he : WellOrderingRel A P.disk) {x : S} (hx : x ∈ P.area) (hy : x ∈ A.carrier) :
    x ∈ A.rim := by
  have hs : P.heart ⊆ A.coreᶜ := (hp P hP A ha he).trans (compl_subset_compl.mpr A.core_sub)
  rw [← (h.good P hP).closure_eq] at hx
  have hc := closure_minimal hs A.core_open.isClosed_compl hx
  exact ⟨hy.1,mem_sphere.mpr (le_antisymm (mem_closedBall.mp hy.2)
    (not_lt.mp (fun hh => hc ⟨hy.1,mem_ball.mpr hh⟩)))⟩

theorem Prioritized.same_disk (hp : Prioritized F R) (h : Partition F R)
    {P Q : PatchTile S} (hP : P ∈ R) (hQ : Q ∈ R)
    {x : S} (hx : x ∈ P.area) (hy : x ∈ Q.area) (ho : x ∉ skeleton F) :
    P.disk = Q.disk := by
  have p := h.good P hP
  have q := h.good Q hQ
  rcases trichotomous (r := WellOrderingRel) P.disk Q.disk with e|e|e
  · exact (ho (mem_biUnion p.mem (hp.on_rim h hQ p.mem e hy (p.in_chart hx)))).elim
  · exact e
  · exact (ho (mem_biUnion q.mem (hp.on_rim h hP q.mem e hx (q.in_chart hy)))).elim

theorem priority_partition (hF : General F) (hc : ∀ x : S, ∃ A ∈ F, x ∈ A.core)
    (tiles : Disk S → Set Tile)
    (h : ∀ A ∈ F, DiskTiling A.c A.r (traceIn A F) (tiles A)) :
    ∃ R : Set (PatchTile S), Partition F R ∧ Prioritized F R := by
  let G := ⋃ A ∈ F, (PatchTile.mk A '' tiles A)
  have hf : G.Finite := hF.finite.biUnion fun A ha => (h A ha).finite.image _
  let R := {P ∈ G | ∀ A ∈ F, WellOrderingRel A P.disk → P.heart ⊆ A.carrierᶜ}
  have mg (P : PatchTile S) (hp : P ∈ G) : P.disk ∈ F ∧ P.tile ∈ tiles P.disk := by
    obtain ⟨A,hA,t,ht,rfl⟩ := mem_iUnion₂.mp hp
    exact ⟨hA,ht⟩
  have hgood (P : PatchTile S) (hp : P ∈ G) : P.Good F :=
    ⟨(mg P hp).1,((h P.disk (mg P hp).1).regular P.tile (mg P hp).2).1⟩
  have before (P Q : PatchTile S) (hp : P ∈ R) (hq : Q ∈ R)
      (hl : WellOrderingRel Q.disk P.disk) : Disjoint P.heart Q.area := by
    have hh := hgood Q hq.1
    exact disjoint_left.mpr fun x hx hy => hp.2 _ hh.mem hl hx (hh.in_chart hy)
  refine ⟨R,⟨hf.subset (fun _ h => h.1),fun P hp => hgood P hp.1,?_,?_⟩,fun _ hp => hp.2⟩
  · intro x
    obtain ⟨A,hA,hx⟩ := hc x
    let C := {d ∈ F | x ∈ d.carrier}
    obtain ⟨d,⟨hd,hxd⟩,hmin⟩ :=
      (IsWellOrder.wf (r := WellOrderingRel)).has_min C ⟨A,hA,A.core_sub hx⟩
    have hz : d.coord x ∈ closedBall d.c d.r := hxd.2
    rw [(h d hd).cover] at hz
    obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hz
    let P : PatchTile S := ⟨d,p⟩
    have hm : P ∈ G := mem_biUnion hd (mem_image_of_mem _ hp)
    have hxP : x ∈ P.area := ⟨d.coord x,hxp,d.coord.left_inv hxd.1⟩
    refine ⟨P,⟨hm,?_⟩,hxP⟩
    intro B hB he
    exact ((hgood P hm).side hB).resolve_left (fun h => hmin B ⟨hB,h hxP⟩ he)
  · intro P hp Q hq hn
    rcases trichotomous (r := WellOrderingRel) Q.disk P.disk with he|he|he
    · exact before P Q hp hq he
    · have hs := mg P hp.1
      have ht := mg Q hq.1
      have hh : P.tile ≠ Q.tile := by
        intro hh
        cases P
        cases Q
        dsimp only at he hh
        subst_vars
        exact hn rfl
      have hq' : Q.tile ∈ tiles P.disk := he ▸ ht.2
      have hd := (h P.disk hs.1).disjoint _ hs.2 _ hq' hh
      have hi := hgood P hp.1
      have hj := hgood Q hq.1
      apply disjoint_left.mpr
      intro x hx hy
      have hz : P.disk.coord x ∈ P.tile.inside := by
        have hg : x ∈ P.area := hi.sub hx
        obtain ⟨z,hz,rfl⟩ := hx
        have hr : z ∈ P.tile.region := by
          rw [← hi.adapted.disk.2.1] at hz
          exact interior_subset hz
        rwa [P.disk.coord.right_inv (hi.fits hr)]
      exact disjoint_left.mp hd hz (by rw [← he];exact hj.in_strip hy)
    · exact (hgood P hp.1).flip (hgood Q hq.1) (before Q P hq hp he)

variable [IsManifold 𝓘(ℂ,ℂ) ⊤ S]

theorem priority_of_cover (hF : General F) (hc : ∀ x : S, ∃ A ∈ F, x ∈ A.core) :
    ∃ R : Set (PatchTile S), Partition F R ∧ Prioritized F R := by
  classical
  have ht (A : Disk S) : ∃ T : Set Tile, A ∈ F → DiskTiling A.c A.r (traceIn A F) T := by
    by_cases ha : A ∈ F
    · obtain ⟨T,hT⟩ := surfaceDiskTiling hF ha
      exact ⟨T,fun _ => hT⟩
    exact ⟨∅,fun h => (ha h).elim⟩
  choose T hT using ht
  exact priority_partition hF hc T hT


end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
