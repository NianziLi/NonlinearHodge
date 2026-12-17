import ComplexFiberBundle.Topology.Surfaces.SurfaceSingleDisk

noncomputable section
open Set Metric Filter
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {F : Set (Disk S)} {R U : Set (PatchTile S)} {V E : Set S}
  {o : PatchTile S} {B : Set (Set S)} {f : TilePoints R → RoundDisk}

/-- An occurrence of an unsewn geometric edge in the boundary of the cut
disk. The tile is part of the index, so both copies are retained. -/
structure FreeSide (R : Set (PatchTile S)) (V : Set S) (B : Set (Set S)) where
  tile : R
  edge : Set S
  mem : edge ∈ tile.val.edges V
  free : edge ∉ B

namespace FreeSide

variable (i : FreeSide R V B)

lemma all : i.edge ∈ allEdges R V := mem_biUnion i.tile.property i.mem

theorem finite (h : EdgePartition F R V) : Finite (FreeSide R V B) := by
  have := h.partition.finite.to_subtype
  have := h.finite.to_subtype
  refine Finite.of_injective (fun j : FreeSide R V B =>
    (j.tile,(⟨j.edge,j.all⟩ : ↥(allEdges R V)))) ?_
  rintro ⟨p,e,hp,hp'⟩ ⟨q,e',hq,hq'⟩ hh
  have hpq : p = q := congrArg Prod.fst hh
  have he : e = e' := congrArg (fun z : R × ↥(allEdges R V) => z.2.val) hh
  subst q e'
  rfl

lemma ext {j : FreeSide R V B} (hp : i.tile.val = j.tile.val) (he : i.edge = j.edge) : i = j := by
  have e := Subtype.ext hp
  cases i
  cases j
  dsimp only at e he
  subst_vars
  rfl

def Partners (i j : FreeSide R V B) : Prop := i.tile.val ≠ j.tile.val ∧ i.edge = j.edge

theorem exists_partner (h : EdgePartition F R V) : ∃! j, i.Partners j := by
  have h₁ := h.paired i.edge i.all
  obtain ⟨P,hp,Q,hq,hn,hh,_⟩ := h₁
  have hs : ∃ j, i.Partners j := by
    rcases (hh _ i.tile.property).mp i.mem with e|e
    · exact ⟨⟨⟨Q,hq⟩,i.edge,(hh _ hq).mpr (Or.inr rfl),i.free⟩,
        fun he => hn (e.symm.trans he),rfl⟩
    · exact ⟨⟨⟨P,hp⟩,i.edge,(hh _ hp).mpr (Or.inl rfl),i.free⟩,
        fun he => hn (he.symm.trans e),rfl⟩
  obtain ⟨j,hj⟩ := hs
  refine ⟨j,hj,fun k hk => k.ext ?_ (hk.2.symm.trans hj.2)⟩
  have hj' : i.edge ∈ j.tile.val.edges V := hj.2 ▸ j.mem
  have hk' : i.edge ∈ k.tile.val.edges V := hk.2 ▸ k.mem
  exact (paired_third (h.paired _ i.all) i.tile.property j.tile.property k.tile.property
    hj.1 i.mem hj' hk').resolve_left (Ne.symm hk.1)

def mate (h : EdgePartition F R V) := (i.exists_partner h).choose

lemma mate_spec (h : EdgePartition F R V) : i.Partners (i.mate h) :=
  (i.exists_partner h).choose_spec.1

lemma mate_twice (h : EdgePartition F R V) : (i.mate h).mate h = i :=
  ((i.mate h).exists_partner h).unique ((i.mate h).mate_spec h)
    ⟨(i.mate_spec h).1.symm,(i.mate_spec h).2.symm⟩

lemma mate_ne (h : EdgePartition F R V) : i.mate h ≠ i :=
  fun e => (i.mate_spec h).1 (congrArg (fun s : FreeSide R V B => s.tile.val) e.symm)

variable [T2Space S]

lemma inside (h : EdgePartition F R V) : i.edge ⊆ i.tile.val.area := by
  have g := h.partition.good _ i.tile.property
  exact (g.edge_frontier i.mem).trans g.compact.isClosed.frontier_subset

def run (h : EdgePartition F R V) := Classical.choice (h.partition.valid_edge i.all).run_exists

def copy (h : EdgePartition F R V) := (i.run h).lift i.tile.property (i.inside h)

def raw (h : EdgePartition F R V) (f : TilePoints R → RoundDisk) : I → RoundDisk :=
  f ∘ i.copy h

lemma same_parameter (h : EdgePartition F R V) {j : FreeSide R V B} (he : i.edge = j.edge)
    (s : I) : tilePoint (i.copy h s) = tilePoint (j.copy h s) := by
  cases i
  cases j
  dsimp only at he
  subst_vars
  rfl

lemma raw_circle (h : EdgePartition F R V) (d : OneDisk R V o B f) (t : I) :
    (i.raw h f t).val ∈ sphere (0:ℂ) 1 :=
  d.sewn.edge_rim h d.tree i.tile.property i.mem i.free
    ⟨(i.run h).run t,i.inside h ((i.run h).mem t)⟩ ((i.run h).mem t)

lemma raw_continuous (h : EdgePartition F R V) (d : OneDisk R V o B f) :
    Continuous (i.raw h f) :=
  d.sewn.continuous.comp ((i.run h).continuous_lift i.tile.property (i.inside h))

lemma raw_injective (h : EdgePartition F R V) (d : OneDisk R V o B f) :
    Function.Injective (i.raw h f) :=
  d.sewn.along_injective (i.run h) i.tile.property i.tile.property (i.inside h)

theorem raw_unique (h : EdgePartition F R V) (d : OneDisk R V o B f) {j : FreeSide R V B}
    {s t : I} (hs : s.val ∈ Ioo (0:ℝ) 1) (he : i.raw h f s = j.raw h f t) : i = j := by
  have hx : tilePoint (i.copy h s) ∈ i.edge \ V := (i.run h).at_interior hs
  have hy : tilePoint (j.copy h t) ∈ j.edge := (j.run h).mem t
  have eq := d.unique (i.copy h s) (j.copy h t) (i.raw_circle h d s) hx.2 he
  refine i.ext (congrArg (fun p : TilePoints R => p.1.val) eq) ?_
  exact h.cuts.agree h.general h.partition h.priority i.all j.all hx (eq ▸ hy)

end FreeSide

variable [T2Space S]

theorem FreeSide.cover (h : EdgePartition F R V) (d : OneDisk R V o B f)
    {z : ℂ} (hz : z ∈ sphere (0:ℂ) 1) :
    ∃ i : FreeSide R V B, ∃ t : I, (i.raw h f t).val = z := by
  obtain ⟨P,hp⟩ := mem_iUnion.mp (d.rim.symm.subset hz)
  obtain ⟨E,⟨he,hn⟩,x,hx,rfl⟩ := mem_iUnion₂.mp hp
  let i : FreeSide R V B := ⟨P,E,he,hn⟩
  obtain ⟨t,ht⟩ := (i.run h).full.symm.subset hx
  have e := tilePoint_same (p := i.copy h t) (q := ⟨P,x⟩) rfl ht
  exact ⟨i,t,congrArg (fun p => (f p).val) e⟩

theorem FreeSide.remainder (h : EdgePartition F R V) (x y : RoundDisk) :
    Remainder V B f x y ↔
      ∃ i : FreeSide R V B, ∃ t : I, i.raw h f t = x ∧ (i.mate h).raw h f t = y := by
  constructor
  · rintro ⟨p,q,⟨hne,E,hE,hp,hq,hx,hy⟩,rfl,rfl⟩
    let i : FreeSide R V B := ⟨p.1,E,hp,hE⟩
    let j : FreeSide R V B := ⟨q.1,E,hq,hE⟩
    have eq : i.mate h = j := (i.exists_partner h).unique (i.mate_spec h) ⟨hne,rfl⟩
    obtain ⟨t,ht⟩ := (i.run h).full.symm.subset hx
    refine ⟨i,t,congrArg f (tilePoint_same (p := i.copy h t) (q := p) rfl ht),?_⟩
    rw [eq]
    exact congrArg f (tilePoint_same (p := j.copy h t) (q := q) rfl
      ((i.same_parameter h (j := j) rfl t).symm.trans (ht.trans hy)))
  · rintro ⟨i,t,rfl,rfl⟩
    have k := i.mate_spec h
    exact ⟨i.copy h t,(i.mate h).copy h t,⟨k.1,i.edge,i.free,i.mem,
      k.2 ▸ (i.mate h).mem,(i.run h).mem t,i.same_parameter h k.2 t⟩,rfl,rfl⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
