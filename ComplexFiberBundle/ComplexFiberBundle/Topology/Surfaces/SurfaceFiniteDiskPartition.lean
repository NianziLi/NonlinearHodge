import ComplexFiberBundle.Topology.Surfaces.SurfaceDiskTiling

noncomputable section
open Set Metric Filter
open scoped Manifold Topology
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {F : Set (Disk S)}


structure PatchTile (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] where
  disk : Disk S
  tile : Tile

namespace PatchTile
variable (P : PatchTile S)
def area := P.disk.coord.symm '' P.tile.region
def heart := P.disk.coord.symm '' P.tile.inside

structure Good (F : Set (Disk S)) : Prop where
  mem : P.disk ∈ F
  adapted : P.tile.Adapted P.disk.c P.disk.r (traceIn P.disk F)

variable {P}
lemma Good.fits (h : P.Good F) : P.tile.region ⊆ P.disk.coord.target :=
  h.adapted.contained.trans P.disk.fits

lemma Good.sub (h : P.Good F) : P.heart ⊆ P.area := by
  apply image_mono
  rw [← h.adapted.disk.2.1]
  exact interior_subset

lemma Good.in_chart (h : P.Good F) : P.area ⊆ P.disk.carrier := by
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨P.disk.coord.map_target (h.fits hz),?_⟩
  change P.disk.coord (P.disk.coord.symm z) ∈ closedBall P.disk.c P.disk.r
  rw [P.disk.coord.right_inv (h.fits hz)]
  exact h.adapted.contained hz

lemma Good.in_strip (h : P.Good F) {x : S} (hx : x ∈ P.area) :
    P.disk.coord x ∈ P.tile.region := by
  obtain ⟨z,hz,rfl⟩ := hx
  rwa [P.disk.coord.right_inv (h.fits hz)]

lemma Good.interior_eq (h : P.Good F) : interior P.area = P.heart := by
  have e := h.adapted.disk.2.1
  unfold heart
  rw [← e]
  apply Subset.antisymm
  · intro x hx
    have ho : IsOpen (P.disk.coord '' interior P.area) :=
      P.disk.coord.isOpen_image_of_subset_source isOpen_interior
        (fun _ hy => (h.in_chart (interior_subset hy)).1)
    have hs : P.disk.coord '' interior P.area ⊆ P.tile.region := by
      rintro _ ⟨_,hy,rfl⟩
      exact h.in_strip (interior_subset hy)
    exact ⟨P.disk.coord x,interior_maximal hs ho (mem_image_of_mem _ hx),
      P.disk.coord.left_inv (h.in_chart (interior_subset hx)).1⟩
  · exact interior_maximal (image_mono interior_subset)
      (P.disk.coord.symm.isOpen_image_of_subset_source isOpen_interior
        (interior_subset.trans h.fits))

lemma Good.compact (h : P.Good F) : IsCompact P.area :=
  h.adapted.disk.1.image_of_continuousOn (P.disk.coord.continuousOn_symm.mono h.fits)

lemma Good.closure_eq [T2Space S] (h : P.Good F) : closure P.heart = P.area := by
  apply Subset.antisymm (closure_minimal h.sub h.compact.isClosed)
  have e := h.adapted.disk.2.2.1
  have hc : ContinuousOn P.disk.coord.symm (closure P.tile.inside) := by
    rw [e]
    exact P.disk.coord.continuousOn_symm.mono h.fits
  have h' := hc.image_closure
  rw [e] at h'
  exact h'

lemma Good.avoids (h : P.Good F) : Disjoint P.heart (skeleton F) := by
  apply disjoint_left.mpr
  intro x hx hg
  have hy := h.in_chart (h.sub hx)
  obtain ⟨z,hz,rfl⟩ := hx
  exact disjoint_left.mp h.adapted.avoids hz ⟨_,⟨hy,hg⟩,P.disk.coord.right_inv
    (h.fits (show z ∈ P.tile.region by rw [← h.adapted.disk.2.1] at hz; exact interior_subset hz))⟩

def coordinateHomeo (h : P.Good F) : ↥P.area ≃ₜ ↥P.tile.region where
  toFun x := ⟨P.disk.coord x.val,h.in_strip x.property⟩
  invFun z := ⟨P.disk.coord.symm z.val,mem_image_of_mem _ z.property⟩
  left_inv x := Subtype.ext (P.disk.coord.left_inv (h.in_chart x.property).1)
  right_inv z := Subtype.ext (P.disk.coord.right_inv (h.fits z.property))
  continuous_toFun :=
    (P.disk.coord.continuousOn.mono
      (show P.area ⊆ P.disk.coord.source from fun _ hx => (h.in_chart hx).1)
      |>.domRestrict).subtype_mk _
  continuous_invFun := (P.disk.coord.continuousOn_symm.mono h.fits).domRestrict.subtype_mk _

lemma Good.disk (h : P.Good F) :
    ∃ e : ↥P.area ≃ₜ ↥(closedBall (0:ℂ) 1),
      ∀ x, (e x).val ∈ ball 0 1 ↔ x.val ∈ P.heart := by
  obtain ⟨H,hi,_⟩ := h.adapted.disk.2.2.2
  refine ⟨(coordinateHomeo h).trans H,?_⟩
  intro x
  rw [Homeomorph.trans_apply,hi]
  change P.disk.coord x.val ∈ P.tile.inside ↔ _
  constructor
  · exact fun hx => ⟨_,hx,P.disk.coord.left_inv (h.in_chart x.property).1⟩
  · rintro ⟨z,hz,e⟩
    rw [← e,P.disk.coord.right_inv (h.fits (by
      rw [← h.adapted.disk.2.1] at hz
      exact interior_subset hz))]
    exact hz

lemma Good.connected (h : P.Good F) : IsPreconnected P.heart := by
  obtain ⟨e,he⟩ := h.disk
  let f : ↥(ball (0:ℂ) 1) → ↥(closedBall (0:ℂ) 1) := fun z =>
    ⟨z.val,ball_subset_closedBall z.property⟩
  have hc : Continuous f := continuous_subtype_val.subtype_mk _
  let := (isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_ball (x := (0:ℂ)) (r := 1)))
  have hh : range (fun z => (e.symm (f z)).val) = P.heart := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      apply (he _).mp
      rw [e.apply_symm_apply]
      exact z.property
    · intro hx
      let y : P.area := ⟨x,h.sub hx⟩
      have hy := (he y).mpr hx
      refine ⟨⟨(e y).val,hy⟩,?_⟩
      change (e.symm (e y)).val = x
      rw [e.symm_apply_apply]
  rw [← hh]
  exact isPreconnected_range (continuous_subtype_val.comp (e.symm.continuous.comp hc))

lemma Good.side [T2Space S] (h : P.Good F) {A : Disk S} (ha : A ∈ F) :
    P.area ⊆ A.carrier ∨ P.heart ⊆ A.carrierᶜ := by
  have he : Disjoint P.heart A.rim := h.avoids.mono_right (fun _ hx => mem_biUnion ha hx)
  rcases A.side h.connected he with hs|hs
  · rw [← h.closure_eq]
    exact Or.inl (closure_minimal (hs.trans A.core_sub) A.carrier_compact.isClosed)
  exact Or.inr hs

end PatchTile

/-- The finite family of closed topological disks before matching their
boundary subdivisions. The open face of one avoids every other closed
face. This includes the actual topology of each open face in the surface. -/
structure Partition (F : Set (Disk S)) (R : Set (PatchTile S)) : Prop where
  finite : R.Finite
  good : ∀ P ∈ R, P.Good F
  cover : ∀ x : S, ∃ P ∈ R, x ∈ P.area
  separate : ∀ P ∈ R, ∀ Q ∈ R, P ≠ Q → Disjoint P.heart Q.area

variable [T2Space S]

lemma PatchTile.Good.flip {P Q : PatchTile S} (hp : P.Good F) (hq : Q.Good F)
    (he : Disjoint Q.heart P.area) : Disjoint P.heart Q.area := by
  have ho : IsOpen P.heart := hp.interior_eq ▸ isOpen_interior
  have hs : Q.heart ⊆ P.heartᶜ := fun _ hx hy => disjoint_left.mp he hx (hp.sub hy)
  rw [← hq.closure_eq]
  exact disjoint_compl_right.mono_right (closure_minimal hs ho.isClosed_compl)

theorem global_partition (hF : General F) (hc : ∀ x : S, ∃ A ∈ F, x ∈ A.core)
    (tiles : Disk S → Set Tile)
    (h : ∀ A ∈ F, DiskTiling A.c A.r (traceIn A F) (tiles A)) :
    ∃ R : Set (PatchTile S), Partition F R := by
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
  refine ⟨R,hf.subset (fun _ h => h.1),fun P hp => hgood P hp.1,?_,?_⟩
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

theorem partition_of_cover (hF : General F) (hc : ∀ x : S, ∃ A ∈ F, x ∈ A.core) :
    ∃ R : Set (PatchTile S), Partition F R := by
  classical
  have ht (A : Disk S) : ∃ T : Set Tile, A ∈ F → DiskTiling A.c A.r (traceIn A F) T := by
    by_cases ha : A ∈ F
    · obtain ⟨T,hT⟩ := surfaceDiskTiling hF ha
      exact ⟨T,fun _ => hT⟩
    exact ⟨∅,fun h => (ha h).elim⟩
  choose T hT using ht
  exact global_partition hF hc T hT

theorem finiteDiskPartition [CompactSpace S] :
    ∃ (F : Set (Disk S)) (R : Set (PatchTile S)), General F ∧
      (∀ x : S, ∃ A ∈ F, x ∈ A.core) ∧ Partition F R ∧
      ∀ P ∈ R, IsCompact P.area ∧ interior P.area = P.heart ∧
        closure P.heart = P.area ∧ Disjoint P.heart (skeleton F) ∧
        ∃ e : ↥P.area ≃ₜ ↥(closedBall (0:ℂ) 1),
          ∀ x, (e x).val ∈ ball 0 1 ↔ x.val ∈ P.heart := by
  obtain ⟨F,hF,hc,_⟩ := finiteDiskCover (S := S)
  obtain ⟨R,h⟩ := partition_of_cover hF hc
  refine ⟨F,R,hF,hc,h,?_⟩
  intro P hp
  have hP := h.good P hp
  exact ⟨hP.compact,hP.interior_eq,hP.closure_eq,hP.avoids,hP.disk⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
