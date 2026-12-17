import ComplexFiberBundle.Topology.Surfaces.SurfaceTreeAssembly

noncomputable section
open Set Metric Filter
open scoped Manifold Topology
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {F : Set (Disk S)} {R U : Set (PatchTile S)} {V E : Set S}
  {P Q T o : PatchTile S} {B : Set (Set S)}
variable {f : TilePoints R → RoundDisk}

/-- The disjoint union after sewing along B alone. -/
abbrev StitchedDisk (R : Set (PatchTile S)) (V : Set S) (B : Set (Set S)) :=
  Quotient (Relation.EqvGen.setoid (Stitch (R := R) V B))

def embedStitched (V : Set S) (B : Set (Set S)) (p : TilePoints R) :
    StitchedDisk R V B := Quotient.mk _ p

/-- Identifications still to perform on the boundary of the single disk. -/
def Remainder (V : Set S) (B : Set (Set S)) (f : TilePoints R → RoundDisk)
    (z w : RoundDisk) : Prop :=
  ∃ p q, Stitch V Bᶜ p q ∧ f p = z ∧ f q = w

abbrev RemainingQuotient (V : Set S) (B : Set (Set S)) (f : TilePoints R → RoundDisk) :=
  Quotient (Relation.EqvGen.setoid (Remainder V B f))

def finishSewing (V : Set S) (B : Set (Set S)) (f : TilePoints R → RoundDisk) (z : RoundDisk) :
    RemainingQuotient V B f := Quotient.mk _ z

namespace Sewn

lemma surjective (j : Sewn V R B f) : Function.Surjective f := by
  intro z
  obtain ⟨p,_,hp⟩ := j.onto z
  exact ⟨p,hp⟩

lemma lift_joins (j : Sewn V R B f) {p q : TilePoints R}
    (e : Relation.EqvGen (EdgeStep V) p q) :
    Relation.EqvGen (Remainder V B f) (f p) (f q) := by
  induction e with
  | rel p q h =>
    obtain ⟨hn,E,he,hq,hx,hy⟩ := h
    by_cases ha : E ∈ B
    · rw [j.respect p q ⟨hn,E,ha,he,hq,hx,hy⟩]
      exact .refl _
    · exact .rel _ _ ⟨p,q,⟨hn,E,ha,he,hq,hx,hy⟩,rfl,rfl⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

lemma evaluate_sound {g : RoundDisk → S} (hg : ∀ p, g (f p) = tilePoint p) {z w : RoundDisk}
    (h : Relation.EqvGen (Remainder V B f) z w) : g z = g w := by
  induction h with
  | rel a b he =>
    obtain ⟨p,q,⟨_,_,_,_,_,_,hh⟩,rfl,rfl⟩ := he
    exact (hg p).trans (hh.trans (hg q).symm)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

theorem disk_homeomorph (j : Sewn V R B f) (h : Partition F R) :
    ∃ e : StitchedDisk R V B ≃ₜ RoundDisk, ∀ p, e (embedStitched V B p) = f p := by
  have := h.finite.to_subtype
  have (P : R) := isCompact_iff_compactSpace.mp (h.good P.val P.property).compact
  let g : StitchedDisk R V B → RoundDisk :=
    Quotient.lift f fun _ _ hs => Joined.congr hs j.respect
  have hc : Continuous g := isQuotientMap_quotient_mk'.continuous_iff.mpr j.continuous
  have hb : Function.Bijective g := by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y ?_
      intro a b he
      exact Quotient.sound (j.exact_fiber a b a.1.property b.1.property he)
    · intro z
      obtain ⟨p,hp⟩ := j.surjective z
      exact ⟨embedStitched V B p,hp⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hb) hc,fun _ => rfl⟩

theorem disk_evaluation (j : Sewn V R B f) (h : Partition F R) :
    ∃ g : RoundDisk → S, Continuous g ∧ ∀ p, g (f p) = tilePoint p := by
  obtain ⟨e,he⟩ := j.disk_homeomorph h
  let k : StitchedDisk R V B → S := Quotient.lift tilePoint fun _ _ hs => Joined.sound hs
  have hc : Continuous k := isQuotientMap_quotient_mk'.continuous_iff.mpr tilePoint_continuous
  refine ⟨k ∘ e.symm,hc.comp e.symm.continuous,?_⟩
  intro p
  rw [← he p,Function.comp_apply,e.symm_apply_apply]
  rfl

theorem recover [T2Space S] (j : Sewn V R B f) (h : EdgePartition F R V) :
    ∃ e : RemainingQuotient V B f ≃ₜ S,
      ∀ p, e (finishSewing V B f (f p)) = tilePoint p := by
  obtain ⟨g,hc,hg⟩ := j.disk_evaluation h.partition
  let k : RemainingQuotient V B f → S :=
    Quotient.lift g fun _ _ hs => evaluate_sound hg hs
  have hk : Continuous k := isQuotientMap_quotient_mk'.continuous_iff.mpr hc
  have hb : Function.Bijective k := by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y ?_
      intro z w
      obtain ⟨p,rfl⟩ := j.surjective z
      obtain ⟨q,rfl⟩ := j.surjective w
      intro he
      have eq := (hg p).symm.trans ((show g (f p) = g (f q) from he).trans (hg q))
      exact Quotient.sound (j.lift_joins (h.edgeStep_complete eq))
    · intro x
      obtain ⟨p,hp⟩ := h.partition.tile_surjective x
      exact ⟨finishSewing V B f (f p),(hg p).trans hp⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k hb) hk,hg⟩

end Sewn

/-- An open edge not yet sewn is traversed only once by each of its two
incident tile copies, with disjoint images in the cut disk. -/
lemma Joined.away {p q : TilePoints R} (e : Joined V B p q)
    (ho : ∀ E ∈ B, tilePoint p ∉ E) : p = q := by
  induction e with
  | rel _ _ h =>
    obtain ⟨_,E,he,_,_,hh,_⟩ := h
    exact (ho E he hh).elim
  | refl => rfl
  | symm a b h ih =>
    have eq := Joined.sound h
    exact (ih (eq.symm ▸ ho)).symm
  | trans a b c _ _ ih ih' =>
    have eq := ih ho
    exact eq.trans (ih' (eq ▸ ho))

theorem Sewn.boundary_unique (j : Sewn V R B f) {p q : TilePoints R}
    (hy : (f p).val ∈ sphere (0:ℂ) 1) (hx : tilePoint p ∉ V)
    (he : f p = f q) : p = q :=
  Joined.away (j.exact_fiber p q p.1.property q.1.property he)
    ((j.rim p p.1.property hx).mp hy).2

/-- The images of the unsewn sides of all tiles in the final disk. -/
def cutBoundary (V : Set S) (B : Set (Set S)) (f : TilePoints R → RoundDisk) : Set ℂ :=
  ⋃ P : R, ⋃ A ∈ (P.val.edges V \ B),
    (fun z : ↥P.val.area => (f ⟨P,z⟩).val) '' {z | z.val ∈ A}

variable [T2Space S]

theorem Sewn.boundary_closed (j : Sewn V R B f) (h : EdgePartition F R V) :
    IsClosed (cutBoundary V B f) := by
  have := h.partition.finite.to_subtype
  apply isClosed_iUnion_of_finite
  intro P
  have hf : (P.val.edges V).Finite :=
    h.finite.subset (fun _ he => mem_biUnion P.property he)
  apply hf.sdiff.isClosed_biUnion
  intro A ha
  have hm : A ∈ allEdges R V := mem_biUnion P.property ha.1
  have hc : IsClosed {z : ↥P.val.area | z.val ∈ A} :=
    (h.arcs A hm).compact.isClosed.preimage continuous_subtype_val
  have := isCompact_iff_compactSpace.mp (h.partition.good P.val P.property).compact
  exact (hc.isCompact.image (continuous_subtype_val.comp
    (j.continuous.comp (continuous_sigmaMk (i := P))))).isClosed

omit [T2Space S] in
lemma finite_copies (h : EdgePartition F R V) (f : TilePoints R → RoundDisk) :
    ((fun p => (f p).val) '' {p : TilePoints R | tilePoint p ∈ V}).Finite := by
  have := h.partition.finite.to_subtype
  let I (P : R) := {s : ↥P.val.area | s.val ∈ V}
  have hi (P : R) : (I P).Finite := h.cuts.finite.of_injOn (f := Subtype.val) (fun _ hx => hx)
    Subtype.val_injective.injOn
  have hf := finite_iUnion (fun P : R => (hi P).image
    (fun s : ↥P.val.area => (f ⟨P,s⟩).val))
  apply hf.subset
  rintro _ ⟨⟨P,x⟩,hx,rfl⟩
  exact mem_iUnion.mpr ⟨P,x,hx,rfl⟩

lemma circle_subset_closed {C A : Set ℂ} (hc : IsClosed C) (ha : A.Finite)
    (hs : sphere (0:ℂ) 1 ⊆ C ∪ A) : sphere (0:ℂ) 1 ⊆ C := by
  intro z hz
  by_contra hn
  have hd : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hp := isPreconnected_sphere hd (0:ℂ) 1
  have ht : sphere (0:ℂ) 1 ⊆ {z} ∪ (C ∪ (A \ {z})) := by
    intro y hy
    by_cases e : y = z
    · exact Or.inl e
    exact Or.inr ((hs hy).imp id fun h => ⟨h,e⟩)
  obtain ⟨y,hy,hy'⟩ : ∃ y ∈ sphere (0:ℂ) 1, y ≠ z := by
    by_cases h : (1:ℂ) = z
    · exact ⟨-1,by simp,by rw [← h]; norm_num⟩
    exact ⟨1,by simp,h⟩
  obtain ⟨w,_,(hw : w = z),h'⟩ := isPreconnected_closed_iff.mp hp _ _ isClosed_singleton
    (hc.union ha.sdiff.isClosed) ht ⟨z,hz,rfl⟩ ⟨y,hy,(ht hy).resolve_left hy'⟩
  subst w
  exact (h'.resolve_left hn).2 rfl

theorem Sewn.boundary_eq (j : Sewn V R B f) (h : EdgePartition F R V)
    (tr : DualTree R V o R B) : cutBoundary V B f = sphere (0:ℂ) 1 := by
  apply Subset.antisymm
  · intro y hy
    obtain ⟨P,hp⟩ := mem_iUnion.mp hy
    obtain ⟨E,he,x,hx,rfl⟩ := mem_iUnion₂.mp hp
    exact j.edge_rim h tr P.property he.1 he.2 x hx
  · refine circle_subset_closed (j.boundary_closed h) (finite_copies h f) ?_
    intro z hz
    obtain ⟨p,hp⟩ := j.surjective ⟨z,sphere_subset_closedBall hz⟩
    have he : (f p).val = z := congrArg Subtype.val hp
    by_cases hx : tilePoint p ∈ V
    · exact Or.inr ⟨p,hx,he⟩
    have hm : (f p).val ∈ sphere (0:ℂ) 1 := he ▸ hz
    obtain ⟨hs,ht⟩ := (j.rim p p.1.property hx).mp hm
    rw [h.boundaries p.1.val p.1.property] at hs
    obtain ⟨E,hE,hh⟩ := mem_iUnion₂.mp hs
    exact Or.inl (mem_iUnion.mpr ⟨p.1,mem_iUnion₂.mpr
      ⟨E,⟨hE,fun h' => ht E h' hh⟩,p.2,hh,he⟩⟩)

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
