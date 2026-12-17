import ComplexFiberBundle.Topology.Surfaces.SurfaceDualTree

noncomputable section
open Set Metric Filter
open scoped Manifold Topology
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {F : Set (Disk S)} {R U : Set (PatchTile S)} {V E : Set S}
  {P Q T o : PatchTile S} {B : Set (Set S)}
abbrev RoundDisk := ↥(closedBall (0:ℂ) 1)
abbrev RoundTime := ↥(Icc (0:ℝ) 1)

structure EdgeRun {S : Type*} (V E : Set S) [TopologicalSpace S] where
  run : RoundTime → S
  continuous : Continuous run
  injective : Function.Injective run
  full : range run = E
  inner : run '' {t | t.val ∈ Ioo (0:ℝ) 1} = E \ V

omit [ChartedSpace ℂ S] in
lemma SurfaceEdge.run_exists (h : SurfaceEdge V E) : Nonempty (EdgeRun V E) := by
  obtain ⟨f,a,b,hab,hc,hi,ee,ei,_⟩ := h
  let g : ℝ → ℝ := fun s => a + (b-a)*s
  have h₀ : g 0 = a := by simp [g]
  have h₁ : g 1 = b := by simp [g]
  have hm : StrictMono g := fun _ _ hs => add_lt_add_right (mul_lt_mul_of_pos_left hs
    (sub_pos.mpr hab)) _
  have hg : Continuous g := by unfold g; fun_prop
  have h₃ : g '' Icc 0 1 = Icc a b := by
    rw [hg.continuousOn.image_Icc_of_monotoneOn zero_le_one (hm.monotone.monotoneOn _),h₀,h₁]
  have h₄ : g '' Ioo 0 1 = Ioo a b := by
    rw [hg.continuousOn.image_Ioo_of_strictMonoOn zero_le_one (hm.strictMonoOn _),h₀,h₁]
  have hs : MapsTo g (Icc 0 1) (Icc a b) := fun _ ht => h₃.subset (mem_image_of_mem _ ht)
  refine ⟨fun t => f (g t.val),(hc.comp hg.continuousOn hs).domRestrict,?_,?_,?_⟩
  · intro x y e
    exact Subtype.ext (hm.injective (hi (hs x.property) (hs y.property) e))
  · rw [ee,← h₃,image_image]
    ext x
    exact ⟨fun ⟨s,hh⟩ => ⟨s.val,s.property,hh⟩,fun ⟨s,hs,hh⟩ => ⟨⟨s,hs⟩,hh⟩⟩
  · rw [ei,← h₄,image_image]
    ext x
    exact ⟨fun ⟨s,hs,hh⟩ => ⟨s.val,hs,hh⟩,
      fun ⟨s,hs,hh⟩ => ⟨⟨s,Ioo_subset_Icc_self hs⟩,hs,hh⟩⟩

/-- Only the edges in B are sewn in this relation. -/
def Stitch (V : Set S) (B : Set (Set S)) (p q : TilePoints R) : Prop :=
  p.1.val ≠ q.1.val ∧ ∃ E ∈ B, E ∈ p.1.val.edges V ∧ E ∈ q.1.val.edges V ∧
    tilePoint p ∈ E ∧ tilePoint p = tilePoint q

abbrev Joined (V : Set S) (B : Set (Set S)) (p q : TilePoints R) :=
  Relation.EqvGen (Stitch V B) p q

namespace Joined
variable {p q : TilePoints R}

lemma sound (s : Joined V B p q) : tilePoint p = tilePoint q := by
  induction s with
  | rel _ _ h =>
    obtain ⟨_,_,_,_,_,_,he⟩ := h
    exact he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

lemma mono (s : Joined V B p q) {B' : Set (Set S)} (hs : B ⊆ B') : Joined V B' p q := by
  induction s with
  | rel _ _ h =>
    obtain ⟨hn,E,he,hh⟩ := h
    exact .rel _ _ ⟨hn,E,hs he,hh⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

lemma congr {Y : Type*} {f : TilePoints R → Y} (s : Joined V B p q)
    (hf : ∀ p q, Stitch V B p q → f p = f q) : f p = f q := by
  induction s with
  | rel a b h => exact hf a b h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

end Joined

/-- A disk obtained at an intermediate stage of sewing. The map is total
on the disjoint sum for convenience. Its geometric meaning is restricted
to the tiles in U. The frontier condition excludes the finite cut set. -/
structure Sewn (V : Set S) (U : Set (PatchTile S)) (B : Set (Set S))
    (f : TilePoints R → RoundDisk) : Prop where
  continuous : Continuous f
  onto : ∀ z, ∃ p, p.1.val ∈ U ∧ f p = z
  respect : ∀ p q, Stitch V B p q → f p = f q
  exact_fiber : ∀ p q, p.1.val ∈ U → q.1.val ∈ U → f p = f q → Joined V B p q
  rim : ∀ p, p.1.val ∈ U → tilePoint p ∉ V →
    ((f p).val ∈ sphere (0:ℂ) 1 ↔ tilePoint p ∈ frontier p.1.val.area ∧
      ∀ E ∈ B, tilePoint p ∉ E)

variable {f : TilePoints R → RoundDisk}

lemma Sewn.sound (j : Sewn V U B f) {p q : TilePoints R}
    (hp : p.1.val ∈ U) (hq : q.1.val ∈ U) (he : f p = f q) : tilePoint p = tilePoint q :=
  Joined.sound (j.exact_fiber p q hp hq he)

variable [T2Space S]

theorem Partition.singleton_sewn (h : Partition F R) (ho : o ∈ R) (V : Set S) :
    ∃ f : TilePoints R → RoundDisk, Sewn V {o} ∅ f := by
  choose e he using fun P : R => (h.good P.val P.property).disk
  let f : TilePoints R → RoundDisk := fun p => e p.1 p.2
  refine ⟨f,continuous_sigma_iff.mpr fun P => (e P).continuous,?_,?_,?_,?_⟩
  · intro z
    let P : R := ⟨o,ho⟩
    exact ⟨⟨P,(e P).symm z⟩,rfl,(e P).apply_symm_apply z⟩
  · rintro _ _ ⟨_,E,he',_⟩
    exact (notMem_empty E he').elim
  · rintro ⟨P,x⟩ ⟨Q,y⟩ (hp : P.val = o) (hq : Q.val = o) hh
    obtain rfl : P = Q := Subtype.ext (hp.trans hq.symm)
    obtain rfl : x = y := (e P).injective hh
    exact .refl _
  · intro p _ _
    have g := h.good p.1.val p.1.property
    have hx := (f p).property
    have hh : (f p).val ∈ ball 0 1 ↔ tilePoint p ∈ p.1.val.heart := he p.1 p.2
    rw [frontier,g.interior_eq,g.compact.isClosed.closure_eq]
    constructor
    · intro hs
      exact ⟨⟨p.2.property,fun hn => (mem_ball.mp (hh.mpr hn)).ne (mem_sphere.mp hs)⟩,
        fun _ he' => (notMem_empty _ he').elim⟩
    · intro hs
      exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp hx)
        (not_lt.mp fun hl => hs.1.2 (hh.mp (mem_ball.mpr hl))))

namespace EdgeRun

variable (a : EdgeRun V E)

omit [ChartedSpace ℂ S] [T2Space S] in
lemma mem (t : RoundTime) : a.run t ∈ E := a.full.subset (mem_range_self t)

def lift (hp : P ∈ R) (hs : E ⊆ P.area) (t : RoundTime) : TilePoints R :=
  ⟨⟨P,hp⟩,⟨a.run t,hs (a.mem t)⟩⟩

omit [T2Space S] in
lemma continuous_lift (hp : P ∈ R) (hs : E ⊆ P.area) : Continuous (a.lift hp hs) :=
  continuous_sigmaMk.comp (a.continuous.subtype_mk _)

omit [ChartedSpace ℂ S] [T2Space S] in
lemma at_interior {t : RoundTime} (ht : t.val ∈ Ioo (0:ℝ) 1) :
    a.run t ∈ E \ V := a.inner.subset (mem_image_of_mem _ ht)

end EdgeRun

namespace Sewn

theorem edge_rim (j : Sewn V U B f) (h : EdgePartition F R V)
    (tr : DualTree R V o U B) (hp : P ∈ U) (he : E ∈ P.edges V) (hn : E ∉ B)
    (x : ↥P.area) (hx : x.val ∈ E) : (f ⟨⟨P,tr.sub hp⟩,x⟩).val ∈ sphere (0:ℂ) 1 := by
  let p : R := ⟨P,tr.sub hp⟩
  let g : ↥P.area → ℂ := fun z => (f ⟨p,z⟩).val
  have hc : Continuous g := continuous_subtype_val.comp
    (j.continuous.comp (continuous_sigmaMk (i := p)))
  let := isCompact_iff_compactSpace.mp (h.partition.good P (tr.sub hp)).compact
  have hcl : IsClosed (Subtype.val '' (g ⁻¹' sphere (0:ℂ) 1)) :=
    ((isClosed_sphere.preimage hc).isCompact.image continuous_subtype_val).isClosed
  have hm : E ∈ allEdges R V := mem_biUnion (tr.sub hp) he
  have hs : E \ V ⊆ Subtype.val '' (g ⁻¹' sphere (0:ℂ) 1) := by
    intro y hy
    have hg := h.partition.good P (tr.sub hp)
    have hfr := hg.edge_frontier he hy.1
    let z : P.area := ⟨y,hg.compact.isClosed.frontier_subset hfr⟩
    refine ⟨z,(j.rim ⟨p,z⟩ hp hy.2).mpr ⟨hfr,?_⟩,rfl⟩
    intro A ha hey
    obtain ⟨Q,hq,_,_,_,ha',_⟩ := tr.selected ha
    have ha'' : A ∈ allEdges R V := mem_biUnion (tr.sub hq) ha'
    exact hn ((h.cuts.agree h.general h.partition h.priority hm ha'' hy hey).symm ▸ ha)
  have he' : E ⊆ Subtype.val '' (g ⁻¹' sphere (0:ℂ) 1) := by
    rw [← (h.partition.valid_edge hm).closure_eq]
    exact closure_minimal hs hcl
  obtain ⟨y,hy,hyx⟩ := he' hx
  obtain rfl : y = x := Subtype.ext hyx
  exact hy

omit [T2Space S] in
lemma along_injective (j : Sewn V U B f)
    (a : EdgeRun V E) (hpr : P ∈ R) (hp : P ∈ U) (hs : E ⊆ P.area) :
    Function.Injective (f ∘ a.lift hpr hs) := by
  intro u v hu
  exact a.injective (j.sound (p := a.lift hpr hs u) (q := a.lift hpr hs v) hp hp hu)

lemma mouth (j : Sewn V U B f) (h : EdgePartition F R V)
    (a : EdgeRun V E) (hpr : P ∈ R) (hp : P ∈ U) (he : E ∈ P.edges V)
    (hqr : Q ∈ R) (hq : Q ∉ U) (he' : E ∈ Q.edges V) (hs : E ⊆ P.area)
    {p : TilePoints R} (hu : p.1.val ∈ U) (hx : tilePoint p ∉ V)
    (hy : tilePoint p ∈ frontier p.1.val.area) :
    (∀ t : RoundTime, t.val ∈ Ioo (0:ℝ) 1 → (f ∘ a.lift hpr hs) t ≠ f p) ↔ tilePoint p ∉ E := by
  constructor
  · intro ht hz
    have hm : E ∈ allEdges R V := mem_biUnion hpr he
    have hn : P ≠ Q := fun e => hq (e ▸ hp)
    have hpe := (h.cuts.on_boundary_iff h.general h.partition h.priority hm p.1.property
      ⟨hz,hx⟩).mp hy
    have eq := (paired_third (h.paired E hm) hpr hqr p.1.property hn he he' hpe).resolve_right
      (fun eq => hq (eq ▸ hu))
    obtain ⟨t,hu',heq⟩ := a.inner.symm.subset (show tilePoint p ∈ E \ V from ⟨hz,hx⟩)
    exact ht t hu' (congrArg f (tilePoint_same (p := a.lift hpr hs t) (q := p) eq.symm heq))
  · intro hn t _ heq
    exact hn (j.sound (p := a.lift hpr hs t) (q := p) hp hu heq ▸ a.mem t)

end Sewn

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
