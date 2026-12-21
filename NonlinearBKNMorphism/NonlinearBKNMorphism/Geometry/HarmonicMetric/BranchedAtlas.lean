import NonlinearBKNMorphism.Examples.Morphisms.WeierstrassSphere
import NonlinearBKNMorphism.Examples.Sections.TorusCharts

/-!
# A complex curve atlas from local parametrizations in a product

The ambient subspace topology is retained. Shrinking inverse germs to
open partial homeomorphisms gives simultaneous control of the two
projections and of the transition functions of the curve.
-/

noncomputable section
namespace NonlinearBKNMorphism.Branched
open Set Filter
open scoped ContDiff Manifold Topology

local notation "J" => 𝓘(ℂ,ℂ)

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] {R : Set (X × Y)}

def Test (q : ℂ → R) (z : ℂ) : Prop :=
  ContMDiffAt J J ∞ (fun t => (q t).val.1) z ∧
  ContMDiffAt J J ∞ (fun t => (q t).val.2) z

structure Patch (R : Set (X × Y)) where
  e : OpenPartialHomeomorph R ℂ
  read : ∀ (q : ℂ → R) z, q z ∈ e.source → Test q z → ContMDiffAt J J ∞ (e ∘ q) z
  write : ∀ z ∈ e.target, Test e.symm z

structure Seed (x : R) where
  coord : R → ℂ
  path : ℂ → X × Y
  center : coord x = 0
  zero : path 0 = x.val
  read : ∀ᶠ y in 𝓝 x, ContinuousAt coord y ∧
    ∀ (q : ℂ → R) z, q z = y → Test q z → ContMDiffAt J J ∞ (coord ∘ q) z
  write : ∀ᶠ t in 𝓝 (0:ℂ), ContMDiffAt J J ∞ (fun u => (path u).1) t ∧
    ContMDiffAt J J ∞ (fun u => (path u).2) t
  left : ∀ᶠ y in 𝓝 x, path (coord y) = y.val
  right : ∀ᶠ t in 𝓝 (0:ℂ), ∃ ht : path t ∈ R, coord ⟨path t,ht⟩ = t

namespace Seed

theorem patch {x : R} (c : Seed x) :
    ∃ P : Patch R, x ∈ P.e.source ∧ P.e x = 0 ∧
      ∀ t ∈ P.e.target, (P.e.symm t).val = c.path t := by
  classical
  let a := c.coord
  let b (t : ℂ) : R := if h : c.path t ∈ R then ⟨c.path t,h⟩ else x
  obtain ⟨U,hU,ou,hx⟩ := mem_nhds_iff.mp (c.read.and c.left)
  obtain ⟨V,hV,ov,hz⟩ := mem_nhds_iff.mp (c.write.and c.right)
  have hb (t : ℂ) (ht : t ∈ V) : (b t).val = c.path t ∧ a (b t) = t := by
    obtain ⟨h,h'⟩ := (hV ht).2
    simp only [b,dite_eq_left h]
    exact ⟨trivial,h'⟩
  have hl (x : R) (hx : x ∈ U) (h : a x ∈ V) : b (a x) = x :=
    Subtype.ext ((hb _ h).1.trans (hU hx).2)
  have ht (t : ℂ) (h : t ∈ V) : Test b t := by
    refine ⟨?_,?_⟩
    · apply (hV h).1.1.congr_of_eventuallyEq
      filter_upwards [ov.eventually_mem h] with v hv
      exact congrArg Prod.fst (hb _ hv).1
    · apply (hV h).1.2.congr_of_eventuallyEq
      filter_upwards [ov.eventually_mem h] with v hv
      exact congrArg Prod.snd (hb _ hv).1
  have ca : ContinuousOn a U := fun _ h => (hU h).1.1.continuousWithinAt
  have cb : ContinuousOn b V := by
    intro t h
    apply ContinuousAt.continuousWithinAt
    exact (Topology.IsInducing.subtypeVal (t := R)).continuousAt_iff.mpr
      ((ht t h).1.continuousAt.prodMk (ht t h).2.continuousAt)
  let e : OpenPartialHomeomorph R ℂ :=
    { toFun := a
      invFun := b
      source := U ∩ a ⁻¹' V
      target := V ∩ b ⁻¹' U
      map_source' := fun v h => ⟨h.2,show b (a v) ∈ U by rw [hl _ h.1 h.2]; exact h.1⟩
      map_target' := fun t h => ⟨h.2,show a (b t) ∈ V by rw [(hb _ h.1).2]; exact h.1⟩
      left_inv' := fun v h => hl _ h.1 h.2
      right_inv' := fun t h => (hb _ h.1).2
      open_source := ca.isOpen_inter_preimage ou ov
      open_target := cb.isOpen_inter_preimage ov ou
      continuousOn_toFun := ca.mono inter_subset_left
      continuousOn_invFun := cb.mono inter_subset_left }
  have hx' : x ∈ e.source := ⟨hx,show c.coord x ∈ V by rwa [c.center]⟩
  exact ⟨⟨e,fun q z h => (hU h.1).1.2 q z rfl,
    fun t h => ht _ h.1⟩,hx',c.center,fun t h => (hb _ h.1).1⟩

end Seed

structure Cover (R : Set (X × Y)) where
  patch : R → Patch R
  source : ∀ x, x ∈ (patch x).e.source

namespace Cover
variable (C : Cover R)

@[instance_reducible] def charts : ChartedSpace ℂ R where
  atlas := Set.range (fun x => (C.patch x).e)
  chartAt x := (C.patch x).e
  mem_chart_source := C.source
  chart_mem_atlas x := Set.mem_range_self x

theorem manifold : letI := C.charts; IsManifold J ∞ R := by
  let _ := C.charts
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ z hz
  exact ((C.patch y).read (C.patch x).e.symm z hz.1.2
    ((C.patch x).write z hz.1.1)).contDiffAt.contDiffWithinAt

theorem smooth_fst : letI := C.charts; ContMDiff J J ∞ (fun x : R => x.val.1) := by
  let _ := C.charts
  let _ := C.manifold
  intro x
  let e := (C.patch x).e
  have hx : x ∈ e.source := C.source x
  have he : ContMDiffAt J J ∞ e x :=
    (contMDiffOn_chart (x := x)).contMDiffAt (e.open_source.mem_nhds hx)
  apply (((C.patch x).write (e x) (e.map_source hx)).1.comp x he).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hx] with y hy
  exact congrArg (fun q : R => q.val.1) (e.left_inv hy).symm

theorem smooth_snd : letI := C.charts; ContMDiff J J ∞ (fun x : R => x.val.2) := by
  let _ := C.charts
  let _ := C.manifold
  intro x
  let e := (C.patch x).e
  have hx : x ∈ e.source := C.source x
  have he : ContMDiffAt J J ∞ e x :=
    (contMDiffOn_chart (x := x)).contMDiffAt (e.open_source.mem_nhds hx)
  apply (((C.patch x).write (e x) (e.map_source hx)).2.comp x he).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hx] with y hy
  exact congrArg (fun q : R => q.val.2) (e.left_inv hy).symm

end Cover
end NonlinearBKNMorphism.Branched
