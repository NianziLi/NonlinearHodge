import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Adapted charts of a fiber product

A pair of charts over the same base chart gives an open partial
homeomorphism of the subspace X ×ₛ Y. Its transition maps are obtained
by retaining just one base coordinate. The smooth and the complex case
use the same construction. No global holomorphic triviality of the maps
to the base is used.
-/

noncomputable section

namespace NonlinearBKNMorphism.Products

open scoped Manifold ContDiff
open Set

variable {X Y S B V W : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
  {p : X → S} {q : Y → S}

abbrev Pairs (p : X → S) (q : Y → S) := {t : X × Y // p t.1 = q t.2}

section Topology

variable [TopologicalSpace B] [TopologicalSpace V] [TopologicalSpace W]

/-- Two adapted coordinate neighborhoods at a point of the fiber product. -/
structure Adapted (B V W : Type*) [TopologicalSpace B] [TopologicalSpace V]
    [TopologicalSpace W] (t : Pairs p q) where
  base : OpenPartialHomeomorph S B
  a : OpenPartialHomeomorph X (B × V)
  b : OpenPartialHomeomorph Y (B × W)
  ha : t.val.1 ∈ a.source
  hb : t.val.2 ∈ b.source
  left : ∀ x ∈ a.source, p x ∈ base.source ∧ (a x).1 = base (p x)
  right : ∀ y ∈ b.source, q y ∈ base.source ∧ (b y).1 = base (q y)

namespace Adapted

variable {t : Pairs p q} (c : Adapted B V W t)

def source := {z : Pairs p q | z.val.1 ∈ c.a.source ∧ z.val.2 ∈ c.b.source}
def target := {r : B × V × W | (r.1,r.2.1) ∈ c.a.target ∧ (r.1,r.2.2) ∈ c.b.target}

def read (z : Pairs p q) := ((c.a z.val.1).1,(c.a z.val.1).2,(c.b z.val.2).2)

theorem same_base (z : Pairs p q) (hz : z ∈ c.source) :
    (c.a z.val.1).1 = (c.b z.val.2).1 := by
  rw [(c.left _ hz.1).2, (c.right _ hz.2).2, z.property]

theorem maps (z : Pairs p q) (hz : z ∈ c.source) : c.read z ∈ c.target := by
  refine ⟨c.a.map_source hz.1, ?_⟩
  unfold read
  dsimp only
  rw [c.same_base z hz]
  exact c.b.map_source hz.2

theorem agree (r : B × V × W) (hr : r ∈ c.target) :
    p (c.a.symm (r.1,r.2.1)) = q (c.b.symm (r.1,r.2.2)) := by
  obtain ⟨hx,h⟩ := c.left _ (c.a.map_target hr.1)
  obtain ⟨hy,k⟩ := c.right _ (c.b.map_target hr.2)
  apply c.base.injOn hx hy
  rw [← h, ← k, c.a.right_inv hr.1, c.b.right_inv hr.2]

open Classical in
def write (r : B × V × W) : Pairs p q :=
  if h : r ∈ c.target then
    ⟨(c.a.symm (r.1,r.2.1), c.b.symm (r.1,r.2.2)), c.agree r h⟩
  else t

theorem write_val (r : B × V × W) (hr : r ∈ c.target) :
    (c.write r).val = (c.a.symm (r.1,r.2.1), c.b.symm (r.1,r.2.2)) := by
  simp [write, hr]

def chart : OpenPartialHomeomorph (Pairs p q) (B × V × W) where
  toFun := c.read
  invFun := c.write
  source := c.source
  target := c.target
  map_source' _ h := c.maps _ h
  map_target' r hr := by
    change (c.write r).val.1 ∈ c.a.source ∧ (c.write r).val.2 ∈ c.b.source
    rw [c.write_val r hr]
    exact ⟨c.a.map_target hr.1,c.b.map_target hr.2⟩
  left_inv' z hz := by
    apply Subtype.ext
    rw [c.write_val _ (c.maps _ hz)]
    apply Prod.ext
    · exact c.a.left_inv hz.1
    · change c.b.symm ((c.a z.val.1).1,(c.b z.val.2).2) = z.val.2
      rw [c.same_base z hz]
      exact c.b.left_inv hz.2
  right_inv' r hr := by
    unfold read
    rw [c.write_val r hr]
    dsimp only
    rw [c.a.right_inv hr.1, c.b.right_inv hr.2]
  open_source :=
    (c.a.open_source.preimage continuous_subtype_val.fst).inter
      (c.b.open_source.preimage continuous_subtype_val.snd)
  open_target :=
    (c.a.open_target.preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      (c.b.open_target.preimage (continuous_fst.prodMk continuous_snd.snd))
  continuousOn_toFun := by
    have h : ContinuousOn (fun z : Pairs p q => c.a z.val.1) c.source :=
      c.a.continuousOn.comp continuous_subtype_val.fst.continuousOn fun _ hz => hz.1
    have k : ContinuousOn (fun z : Pairs p q => c.b z.val.2) c.source :=
      c.b.continuousOn.comp continuous_subtype_val.snd.continuousOn fun _ hz => hz.2
    exact h.fst.prodMk (h.snd.prodMk k.snd)
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_induced_rng.mpr
    have h := c.a.continuousOn_symm.comp_continuous
      (f := fun r : c.target => (r.val.1,r.val.2.1))
      (continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.fst)
      (fun r => r.property.1)
    have k := c.b.continuousOn_symm.comp_continuous
      (f := fun r : c.target => (r.val.1,r.val.2.2))
      (continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.snd)
      (fun r => r.property.2)
    change Continuous fun r : c.target => (c.write r.val).val
    rw [show (fun r : c.target => (c.write r.val).val) = _ from
      funext fun r => c.write_val r.val r.property]
    exact h.prodMk k

end Adapted

@[instance_reducible]
def fiberAtlas (C : ∀ t : Pairs p q, Adapted B V W t) :
    ChartedSpace (B × V × W) (Pairs p q) where
  chartAt t := (C t).chart
  atlas := range (fun t => (C t).chart)
  mem_chart_source t := ⟨(C t).ha,(C t).hb⟩
  chart_mem_atlas t := ⟨t,rfl⟩

end Topology

section Transitions

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- In the complex case this is the holomorphic change-of-coordinates
calculation of Lemma 6.1. In the real case it works for smooth charts. -/
theorem transition {t u : Pairs p q} (c : Adapted B V W t) (d : Adapted B V W u)
    (h : ContDiffOn 𝕜 ∞ (d.a ∘ c.a.symm) {y | y ∈ c.a.target ∧ c.a.symm y ∈ d.a.source})
    (k : ContDiffOn 𝕜 ∞ (d.b ∘ c.b.symm) {y | y ∈ c.b.target ∧ c.b.symm y ∈ d.b.source}) :
    ContDiffOn 𝕜 ∞ (d.chart ∘ c.chart.symm)
      {y | y ∈ c.chart.target ∧ c.chart.symm y ∈ d.chart.source} := by
  let U := {y | y ∈ c.chart.target ∧ c.chart.symm y ∈ d.chart.source}
  let f := fun r : B × V × W => (r.1,r.2.1)
  let g := fun r : B × V × W => (r.1,r.2.2)
  have hf : ContDiffOn 𝕜 ∞ f U := (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn
  have hg : ContDiffOn 𝕜 ∞ g U := (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn
  have hm : MapsTo f U {y | y ∈ c.a.target ∧ c.a.symm y ∈ d.a.source} := by
    intro r hr
    have hz : (c.write r).val.1 ∈ d.a.source := hr.2.1
    rw [c.write_val _ hr.1] at hz
    exact ⟨hr.1.1,hz⟩
  have hn : MapsTo g U {y | y ∈ c.b.target ∧ c.b.symm y ∈ d.b.source} := by
    intro r hr
    have hz : (c.write r).val.2 ∈ d.b.source := hr.2.2
    rw [c.write_val _ hr.1] at hz
    exact ⟨hr.1.2,hz⟩
  have hh := h.comp hf hm
  have hk := k.comp hg hn
  refine (hh.fst.prodMk (hh.snd.prodMk hk.snd)).congr ?_
  intro r hr
  change d.read (c.write r) = _
  unfold Adapted.read
  rw [c.write_val _ hr.1]
  rfl

/-- The real or complex manifold structure induced by an adapted atlas.
The two hypotheses are compatibility of the original factor charts. -/
theorem product_manifold (C : ∀ t : Pairs p q, Adapted B V W t)
    (h : ∀ t u, ContDiffOn 𝕜 ∞ ((C u).a ∘ (C t).a.symm)
      {y | y ∈ (C t).a.target ∧ (C t).a.symm y ∈ (C u).a.source})
    (k : ∀ t u, ContDiffOn 𝕜 ∞ ((C u).b ∘ (C t).b.symm)
      {y | y ∈ (C t).b.target ∧ (C t).b.symm y ∈ (C u).b.source}) :
    letI := fiberAtlas C
    IsManifold 𝓘(𝕜, B × V × W) ∞ (Pairs p q) := by
  let _ := fiberAtlas C
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨t,rfl⟩ ⟨u,rfl⟩
  exact (transition (C t) (C u) (h t u) (k t u)).mono fun r hr => hr.1

end Transitions
end NonlinearBKNMorphism.Products
