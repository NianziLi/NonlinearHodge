import ComplexFiberBundle.Topology.Surfaces.SurfaceEdgeParameters
import ComplexFiberBundle.Topology.Surfaces.SurfaceTileIncidence

noncomputable section
open Set Metric Filter
open scoped Manifold Topology
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {F : Set (Disk S)} {R : Set (PatchTile S)} {V : Set S}

/-- The disjoint sum of the closed tiles, without any identifications. -/
abbrev TilePoints (R : Set (PatchTile S)) := Σ P : R, ↥P.val.area

def tilePoint (p : TilePoints R) : S := p.2.val

/-- The generators only glue copies of the same point of a common edge,
including its endpoints. They make no additional vertex identifications. -/
def EdgeStep (V : Set S) (p q : TilePoints R) : Prop :=
  p.1.val ≠ q.1.val ∧ ∃ E ∈ p.1.val.edges V, E ∈ q.1.val.edges V ∧
    tilePoint p ∈ E ∧ tilePoint p = tilePoint q

abbrev EdgeQuotient (R : Set (PatchTile S)) (V : Set S) :=
  Quotient (Relation.EqvGen.setoid (EdgeStep (R := R) V))

def glueTilePoint (V : Set S) (p : TilePoints R) : EdgeQuotient R V := Quotient.mk _ p

theorem tilePoint_continuous : Continuous (tilePoint (R := R)) :=
  continuous_sigma_iff.mpr fun _ => continuous_subtype_val

lemma tilePoint_same {p q : TilePoints R} (hp : p.1.val = q.1.val)
    (he : tilePoint p = tilePoint q) : p = q := by
  obtain ⟨P,s⟩ := p
  obtain ⟨Q,t⟩ := q
  have eq : P = Q := Subtype.ext hp
  subst Q
  obtain rfl : s = t := Subtype.ext he
  rfl

theorem edgeStep_sound {p q : TilePoints R} (h : Relation.EqvGen (EdgeStep V) p q) :
    tilePoint p = tilePoint q := by
  induction h with
  | rel a b h =>
    obtain ⟨_,_,_,_,_,he⟩ := h
    exact he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

/-- Evaluation on the quotient by edge identifications. -/
def edgeEvaluation (R : Set (PatchTile S)) (V : Set S) : EdgeQuotient R V → S :=
  Quotient.lift tilePoint fun _ _ h => edgeStep_sound h

theorem edgeEvaluation_continuous : Continuous (edgeEvaluation R V) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr tilePoint_continuous

theorem Partition.tile_surjective (h : Partition F R) :
    Function.Surjective (tilePoint (R := R)) := by
  intro x
  obtain ⟨P,hp,hx⟩ := h.cover x
  exact ⟨⟨⟨P,hp⟩,⟨x,hx⟩⟩,rfl⟩

variable [T2Space S]

theorem EdgePartition.edgeStep_complete (h : EdgePartition F R V)
    {p q : TilePoints R} (he : tilePoint p = tilePoint q) :
    Relation.EqvGen (EdgeStep V) p q := by
  let D (P : PatchTile S) := ∃ r : TilePoints R, r.1.val = P ∧
    Relation.EqvGen (EdgeStep V) p r
  have eq : tilePoint p ∈ q.1.val.area := he.symm ▸ q.2.property
  have hd : D p.1.val := ⟨p,rfl,.refl p⟩
  have hc (A : PatchTile S) (_ : A ∈ R) (B : PatchTile S) (hb : B ∈ R)
      (hn : A ≠ B) (E : Set S) (hae : E ∈ A.edges V) (hbe : E ∈ B.edges V)
      (hx : tilePoint p ∈ E) (ha : D A) : D B := by
    have g := h.partition.good B hb
    have hm := g.compact.isClosed.frontier_subset (g.edge_frontier hbe hx)
    let z : TilePoints R := ⟨⟨B,hb⟩,⟨tilePoint p,hm⟩⟩
    obtain ⟨r,rfl,hr⟩ := ha
    have e := edgeStep_sound hr
    have hs : EdgeStep V r z := ⟨hn,E,hae,hbe,e ▸ hx,e.symm⟩
    exact ⟨z,rfl,.trans _ _ _ hr (.rel _ _ hs)⟩
  obtain ⟨r,hr,ht⟩ := h.incidence_connected p.1.property q.1.property p.2.property eq D hc hd
  have eh := tilePoint_same hr ((edgeStep_sound ht).symm.trans he)
  exact eh ▸ ht

theorem EdgePartition.edge_iff (h : EdgePartition F R V) (p q : TilePoints R) :
    glueTilePoint V p = glueTilePoint V q ↔ tilePoint p = tilePoint q :=
  ⟨fun e => congrArg (edgeEvaluation R V) e,fun e => Quotient.sound (h.edgeStep_complete e)⟩

theorem EdgePartition.evaluation_bijective (h : EdgePartition F R V) :
    Function.Bijective (edgeEvaluation R V) := by
  constructor
  · intro u v
    refine Quotient.inductionOn₂ u v ?_
    intro p q he
    exact (h.edge_iff p q).mpr he
  · intro x
    obtain ⟨p,hp⟩ := h.partition.tile_surjective x
    exact ⟨glueTilePoint V p,hp⟩

theorem EdgePartition.evaluation_homeomorph (h : EdgePartition F R V) :
    ∃ e : EdgeQuotient R V ≃ₜ S, ∀ p : TilePoints R, e (glueTilePoint V p) = tilePoint p := by
  have := h.partition.finite.to_subtype
  have (P : R) := isCompact_iff_compactSpace.mp (h.partition.good P.val P.property).compact
  let e := Equiv.ofBijective (edgeEvaluation R V) h.evaluation_bijective
  have hc : Continuous e := edgeEvaluation_continuous
  exact ⟨hc.homeoOfEquivCompactToT2,fun _ => rfl⟩

theorem compactSurfaceEdgeQuotient [IsManifold 𝓘(ℂ,ℂ) ⊤ S] [CompactSpace S] :
    ∃ (F : Set (Disk S)) (R : Set (PatchTile S)) (V : Set S), EdgePartition F R V ∧ PairingData R V ∧
      ∃ e : EdgeQuotient R V ≃ₜ S, ∀ p : TilePoints R, e (glueTilePoint V p) = tilePoint p := by
  obtain ⟨F,R,V,h⟩ := finiteEdgePartition (S := S)
  exact ⟨F,R,V,h,h.pairing,h.evaluation_homeomorph⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
