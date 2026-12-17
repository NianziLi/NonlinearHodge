import ComplexFiberBundle.Topology.Surfaces.VerticalTraceGraphs
import ComplexFiberBundle.Topology.Surfaces.VerticalStripCover

noncomputable section
open Set Metric Filter
open scoped Manifold Topology
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {K : Set ℂ} {B : Set Branch} {c : ℂ} {r a b : ℝ}

structure Tile where
  left : ℝ
  right : ℝ
  low : ℝ → ℝ
  high : ℝ → ℝ

namespace Tile
variable (p : Tile)
def region := strip p.left p.right p.low p.high
def inside := openStrip p.left p.right p.low p.high

structure Adapted (c : ℂ) (r : ℝ) (K : Set ℂ) : Prop where
  lt : p.left < p.right
  lo : ContinuousOn p.low (Icc p.left p.right)
  hi : ContinuousOn p.high (Icc p.left p.right)
  between : ∀ t ∈ Ioo p.left p.right, p.low t < p.high t
  base_mem : ∀ t ∈ Icc p.left p.right, (⟨t,p.low t⟩ : ℂ) ∈ K
  top_mem : ∀ t ∈ Icc p.left p.right, (⟨t,p.high t⟩ : ℂ) ∈ K
  contained : p.region ⊆ closedBall c r
  avoids : Disjoint p.inside K

def IsDisk : Prop :=
  IsCompact p.region ∧ interior p.region = p.inside ∧ closure p.inside = p.region ∧
    ∃ e : ↥p.region ≃ₜ ↥(closedBall (0:ℂ) 1),
      (∀ z, (e z).val ∈ ball 0 1 ↔ z.val ∈ p.inside) ∧
      ∀ z, (e z).val ∈ sphere 0 1 ↔ z.val ∈ frontier p.region

lemma Adapted.disk {p : Tile} (h : p.Adapted c r K) : p.IsDisk :=
  ⟨strip_compact h.lt h.lo h.hi h.between,strip_interior h.lo h.hi,
    closure_openStrip h.lt h.lo h.hi h.between,strip_disk h.lt h.lo h.hi h.between⟩

end Tile

theorem tiles_in_gap (h : CutTrace K B) (hK : K ⊆ closedBall c r)
    (hc : sphere c r ⊆ K) (g : Gap (slices c r B) a b) :
    ∃ T : Set Tile, T.Finite ∧ (∀ p ∈ T, p.Adapted c r K ∧ p.left = a ∧ p.right = b) ∧
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → Disjoint p.inside q.region) ∧
      ∀ z ∈ ball c r, z.re ∈ Ioo a b → ∃ p ∈ T, z ∈ p.region := by
  classical
  have hfin : (active B a b).Finite := h.finite.subset (fun _ hp => hp.1)
  let := hfin.fintype
  obtain ⟨f,hf,hi,he,hm⟩ := slab_graphs h g
  obtain ⟨T,ht,hu,hd,hcov⟩ := slabCover g.lt f hf hi
  let build : ↥(active B a b) × ↥(active B a b) → Tile := fun p => ⟨a,b,f p.1,f p.2⟩
  refine ⟨build '' T,(Set.toFinite T).image _,?_,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    refine ⟨⟨g.lt,hf _,hf _,ht p hp,hm _,hm _,?_,?_⟩,rfl,rfl⟩
    · intro z hz
      exact vertical_inside (hK (hm _ _ hz.1)) (hK (hm _ _ hz.1)) hz.2
    · apply disjoint_left.mpr
      intro z hz hzk
      obtain ⟨i,e⟩ := (he z hz.1).mp hzk
      exact hu p hp z hz i e
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hn
    exact hd p hp q hq (fun e => hn (congrArg build e))
  · intro z hz hx
    obtain ⟨u,v,hu,hv,hs,hs'⟩ := vertical_bounds hz
    obtain ⟨i,ei⟩ := (he ⟨z.re,u⟩ hx).mp (hc hs)
    obtain ⟨j,ej⟩ := (he ⟨z.re,v⟩ hx).mp (hc hs')
    change u = f i z.re at ei
    change v = f j z.re at ej
    obtain ⟨p,hp,hz'⟩ := hcov z (Ioo_subset_Icc_self hx) i j
      (by intro h; subst j; linarith)
      (by rw [← ei,← ej]; exact ⟨hu.le,hv.le⟩)
    exact ⟨build p,⟨p,hp,rfl⟩,hz'⟩

def neighboring (C : Set ℝ) := {q : ℝ × ℝ | Gap C q.1 q.2}

structure DiskTiling (c : ℂ) (r : ℝ) (K : Set ℂ) (T : Set Tile) : Prop where
  finite : T.Finite
  regular : ∀ p ∈ T, p.Adapted c r K ∧ p.IsDisk
  cover : closedBall c r = ⋃ p ∈ T, p.region
  disjoint : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → Disjoint p.inside q.region

theorem diskTiling (hr : 0 < r) (h : CutTrace K B) (hK : K ⊆ closedBall c r)
    (hc : sphere c r ⊆ K) : ∃ T : Set Tile, DiskTiling c r K T := by
  have hs := slices_finite c r h.finite
  have hn : (neighboring (slices c r B)).Finite :=
    (hs.prod hs).subset (fun _ g => ⟨g.left,g.right⟩)
  let := hn.to_subtype
  choose T ht hreg hd hcov using fun q : ↥(neighboring (slices c r B)) =>
    tiles_in_gap h hK hc (show Gap _ q.val.1 q.val.2 from q.property)
  let R := ⋃ i, T i
  have hf : R.Finite := finite_iUnion ht
  have ha (p) (hp : p ∈ R) : p.Adapted c r K := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    exact (hreg i p hi).1
  refine ⟨R,hf,fun p hp => ⟨ha p hp,(ha p hp).disk⟩,?_,?_⟩
  · apply Subset.antisymm
    · apply disk_cover_of_slabs hr h.finite
        (hf.isClosed_biUnion fun p hp => (ha p hp).disk.1.isClosed)
      intro a b g z hz hx
      let i : ↥(neighboring (slices c r B)) := ⟨(a,b),g⟩
      obtain ⟨p,hp,hz⟩ := hcov i z hz hx
      exact mem_biUnion (mem_iUnion.mpr ⟨i,hp⟩) hz
    · intro z hz
      obtain ⟨p,hp,hz⟩ := mem_iUnion₂.mp hz
      exact (ha p hp).contained hz
  · intro p hp q hq e
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp hq
    apply disjoint_left.mpr
    intro z hz hz'
    have hl : z.re ∈ Ioo i.val.1 i.val.2 := by
      rw [← (hreg i p hi).2.1,← (hreg i p hi).2.2];exact hz.1
    have hr : z.re ∈ Icc j.val.1 j.val.2 := by
      rw [← (hreg j q hj).2.1,← (hreg j q hj).2.2];exact hz'.1
    have ee := Gap.eq i.property j.property hl hr
    have eij : i = j := Subtype.ext (Prod.ext ee.1 ee.2)
    subst j
    exact disjoint_left.mp (hd i p hi q hj e) hz hz'

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ,ℂ) ⊤ S] [T2Space S] {F : Set (Disk S)}

/-- Each member of the actual cover admits a finite subdivision into
closed topological disks whose open faces meet none of the circles.
Both graph sides of each strip are contained in the actual trace. -/
theorem surfaceDiskTiling (hF : General F) {A : Disk S} (ha : A ∈ F) :
    ∃ T : Set Tile, DiskTiling A.c A.r (traceIn A F) T := by
  obtain ⟨B,h⟩ := trace_branches hF ha
  exact diskTiling A.pos h (traceIn_subset A F) (sphere_subset_traceIn ha)

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
