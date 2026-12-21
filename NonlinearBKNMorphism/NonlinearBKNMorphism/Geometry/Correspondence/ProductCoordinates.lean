import NonlinearBKNMorphism.Geometry.Correspondence.ProductCharts
import NonlinearBKNMorphism.Geometry.Correspondence.BundleCharts

/-!
# Product charts above a fixed base atlas

Over each base patch choose a single bundle trivialization. All charts
on its fibers use that same trivialization, so the parametrization of
one fiber is independent of the chosen chart on the model fiber. The
construction specifies no measure on the total space.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Filter Set MeasureTheory
open scoped Manifold ContDiff Topology
open NzLean.ComplexGeometry.Definition21 NzLean.DifferentialGeometry.Bundle214
open NzLean.RelativelyKahlerFibrations.Definition42

section Charts

variable {B V S Y X : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    [TopologicalSpace Y] [MeasurableSpace Y] [ChartedSpace V Y]
    [TopologicalSpace X] [ChartedSpace (B × V) X]
    {σ : Measure S} {τ : Measure B} {δ : Measure Y} {dV : Measure V}

/-- A cover indexed by all pairs of a base chart and a fiber chart.
The target is the full product of the two coordinate ranges. -/
structure ProductCoordinates (A : VolumeAtlas σ τ) (C : VolumeAtlas δ dV)
    (π : X → S) where
  c : Fin A.count → Fin C.count → OpenPartialHomeomorph X (B × V)
  covers : ∀ x, ∃ i a, x ∈ (c i a).source
  forward : ∀ i a, ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ (c i a) (c i a).source
  inverse : ∀ i a, ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ (c i a).symm (c i a).target
  maps : ∀ i a x, x ∈ (c i a).source → π x ∈ (A.patch i).chart.source
  projects : ∀ i a x, x ∈ (c i a).source → (c i a x).1 = (A.patch i).chart (π x)
  target : ∀ i a, (c i a).target = (A.patch i).chart.target ×ˢ (C.patch a).chart.target
  fiber : ∀ i b, b ∈ (A.patch i).chart.target →
    Y ≃ {x // π x = (A.patch i).chart.symm b}
  inside : ∀ i b hb a y, y ∈ (C.patch a).chart.source →
    (fiber i b hb y).val ∈ (c i a).source
  product : ∀ i b hb a y, y ∈ (C.patch a).chart.source →
    c i a (fiber i b hb y).val = (b,(C.patch a).chart y)

namespace ProductCoordinates

variable {A : VolumeAtlas σ τ} {C : VolumeAtlas δ dV} {π : X → S}
    (Q : ProductCoordinates A C π)

theorem inverse_product (i : Fin A.count) (b : B) (hb : b ∈ (A.patch i).chart.target)
    (a : Fin C.count) (z : V) (hz : z ∈ (C.patch a).chart.target) :
    (Q.c i a).symm (b,z) = (Q.fiber i b hb ((C.patch a).chart.symm z)).val := by
  have hy := (C.patch a).chart.map_target hz
  have h := (Q.c i a).left_inv (Q.inside i b hb a _ hy)
  rwa [Q.product i b hb a _ hy, (C.patch a).chart.right_inv hz] at h

/-- Once the chosen total volume atlas contains these charts, all
geometric fields of ProductCharts come from the original bundle. -/
def toProductCharts [MeasurableSpace X]
    {μ : Measure X} {ν : Measure (B × V)} (T : VolumeAtlas μ ν)
    (patch : Fin A.count → Fin C.count → Fin T.count)
    (chart : ∀ i a, (T.patch (patch i a)).chart = Q.c i a)
    (index : (Fin A.dim ⊕ Fin C.dim) ≃ Fin T.dim)
    (base : ∀ j, T.basis (index (.inl j)) = (A.basis j,0))
    (vertical : ∀ r, T.basis (index (.inr r)) = (0,C.basis r)) :
    ProductCharts T A C π where
  patch := patch
  index := index
  base := base
  vertical := vertical
  fiber := Q.fiber
  inside i b hb a y hy := by rw [chart]; exact Q.inside i b hb a y hy
  product i b hb a y hy := by rw [chart]; exact Q.product i b hb a y hy

end ProductCoordinates
end Charts

namespace ProductCoordinates
universe u v w z

variable {E F : Type u} {Z : Type v} {N : Type w} {Y : Type z}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (E × F) Z] [IsManifold 𝓘(ℝ, E × F) ∞ Z]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) 1 N]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
  (P : ComplexFiberBundleOver E F Z N Y)

variable [IsManifold 𝓘(ℝ,E) ∞ N]

private theorem product_smooth {U : Set N} {e : OpenPartialHomeomorph Z (N × Y)}
    (tr : SmoothTrivialization (B := E) (V := F) P.f U e)
    (k : OpenPartialHomeomorph N E) (l : OpenPartialHomeomorph Y F)
    (reg : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ k k.source)
    (inv : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ k.symm k.target)
    (fr : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ l l.source)
    (fi : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ l.symm l.target) :
    let q := e.trans (k.prod l)
    ContMDiffOn 𝓘(ℝ,E × F) 𝓘(ℝ,E × F) ∞ q q.source ∧
      ContMDiffOn 𝓘(ℝ,E × F) 𝓘(ℝ,E × F) ∞ q.symm q.target := by
  let q := e.trans (k.prod l)
  constructor
  · intro x hx
    have hx' : x ∈ e.source ∧ (e x).1 ∈ k.source ∧ (e x).2 ∈ l.source := hx
    let b := chartAt E (e x).1
    let d := chartAt F (e x).2
    have hb : (e x).1 ∈ b.source := mem_chart_source _ _
    have hd : (e x).2 ∈ d.source := mem_chart_source _ _
    have hn := (e.continuousAt hx'.1).preimage_mem_nhds
      ((b.open_source.prod d.open_source).mem_nhds
        (show e x ∈ b.source ×ˢ d.source from ⟨hb,hd⟩))
    have h₀ := ((ContinuousLinearMap.snd ℝ E F).contDiff.contMDiff _).comp x
      ((tr.forward_smooth (e x).1 (e x).2).contMDiffAt
        (inter_mem (e.open_source.mem_nhds hx'.1) hn))
    have hi : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ d.symm d.target := contMDiffOn_chart_symm
    have h₂ : ContMDiffAt 𝓘(ℝ,E × F) 𝓘(ℝ,F) ∞ (fun z => (e z).2) x := by
      apply ((hi.contMDiffAt (d.open_target.mem_nhds (d.map_source hd))).comp x h₀
        (f := fun z => d (e z).2)).congr_of_eventuallyEq
      filter_upwards [hn] with z hz
      exact (d.left_inv hz.2).symm
    have hk : P.f x ∈ k.source := by rw [← tr.over_base _ hx'.1]; exact hx'.2.1
    have h₁ := (reg.contMDiffAt (k.open_source.mem_nhds hk)).comp x (P.smooth x)
    have h₃ := (fr.contMDiffAt (l.open_source.mem_nhds hx'.2.2)).comp x h₂
    apply ContMDiffAt.contMDiffWithinAt
    apply (h₁.prodMk_space h₃).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hx'.1] with z hz
    exact Prod.ext (congrArg k (tr.over_base _ hz)) rfl
  · intro t ht
    have ht' : (t.1 ∈ k.target ∧ t.2 ∈ l.target) ∧
        (k.symm t.1,l.symm t.2) ∈ e.target := ht
    let b := chartAt E (k.symm t.1)
    let d := chartAt F (l.symm t.2)
    have hb : k.symm t.1 ∈ b.source := mem_chart_source _ _
    have hd : l.symm t.2 ∈ d.source := mem_chart_source _ _
    have hc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ b b.source := contMDiffOn_chart
    have hf : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ d d.source := contMDiffOn_chart
    let g (z : E × F) := (b (k.symm z.1),d (l.symm z.2))
    have hg : ContMDiffAt 𝓘(ℝ,E × F) 𝓘(ℝ,E × F) ∞ g t := by
      have h₁ := (inv.contMDiffAt (k.open_target.mem_nhds ht'.1.1)).comp t
        (ContinuousLinearMap.fst ℝ E F).contDiff.contMDiff.contMDiffAt
      have h₂ := (fi.contMDiffAt (l.open_target.mem_nhds ht'.1.2)).comp t
        (ContinuousLinearMap.snd ℝ E F).contDiff.contMDiff.contMDiffAt
      exact ((hc.contMDiffAt (b.open_source.mem_nhds hb)).comp t h₁).prodMk_space
        ((hf.contMDiffAt (d.open_source.mem_nhds hd)).comp t h₂)
    let r := e.trans (b.prod d)
    have hr : g t ∈ r.target := by
      refine ⟨⟨b.map_source hb,d.map_source hd⟩,?_⟩
      change (b.symm (b (k.symm t.1)),d.symm (d (l.symm t.2))) ∈ e.target
      rw [b.left_inv hb, d.left_inv hd]
      exact ht'.2
    have hi : ContMDiffOn 𝓘(ℝ,E × F) 𝓘(ℝ,E × F) ∞ r.symm r.target :=
      (tr.inverse_smooth (k.symm t.1) (l.symm t.2)).mono (fun _ h => ⟨h.1.1,h.1.2,h.2⟩)
    apply ContMDiffAt.contMDiffWithinAt
    apply ((hi.contMDiffAt (r.open_target.mem_nhds hr)).comp t hg).congr_of_eventuallyEq
    have h₁ := (k.continuousAt_symm ht'.1.1).comp (continuousAt_fst (p := t))
    have h₂ := (l.continuousAt_symm ht'.1.2).comp (continuousAt_snd (p := t))
    filter_upwards [h₁.preimage_mem_nhds (b.open_source.mem_nhds hb),
      h₂.preimage_mem_nhds (d.open_source.mem_nhds hd)] with z hz₁ hz₂
    change e.symm (k.symm z.1,l.symm z.2) =
      e.symm (b.symm (b (k.symm z.1)),d.symm (d (l.symm z.2)))
    rw [b.left_inv (show k.symm z.1 ∈ b.source from hz₁),
      d.left_inv (show l.symm z.2 ∈ d.source from hz₂)]

variable [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace N] [MeasurableSpace Y]
    {σ : Measure N} {τ : Measure E} {δ : Measure Y} {dV : Measure F}

/-- A single trivialization above each base patch suffices to build all
the product charts, for any smooth volume atlas of the model fiber. -/
def ofBundle (A : VolumeAtlas σ τ) (C : VolumeAtlas δ dV)
    (hA : ∀ i, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (A.patch i).chart (A.patch i).chart.source)
    (hA' : ∀ i, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (A.patch i).chart.symm (A.patch i).chart.target)
    (hC : ∀ a, ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (C.patch a).chart (C.patch a).chart.source)
    (hC' : ∀ a, ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (C.patch a).chart.symm (C.patch a).chart.target)
    (tr : ∀ i, ∃ (U : Set N) (e : OpenPartialHomeomorph Z (N × Y)), (A.patch i).chart.source ⊆ U ∧
      SmoothTrivialization (B := E) (V := F) P.f U e) :
    ProductCoordinates A C P.f := by
  choose U e sub he using tr
  let k (i : Fin A.count) := (A.patch i).chart
  let l (a : Fin C.count) := (C.patch a).chart
  have h (i : Fin A.count) (a : Fin C.count) :=
    product_smooth P (he i) (k i) (l a) (hA i) (hA' i) (hC a) (hC' a)
  have eqv (i : Fin A.count) (b : E) (hb : b ∈ (k i).target) :=
    fiberCoordinates P (U i) (e i) (he i) _ (sub i ((k i).map_target hb))
  have mem (i : Fin A.count) (b : E) (hb : b ∈ (k i).target) (y : Y) :
      ((k i).symm b, y) ∈ (e i).target := by
    rw [(he i).target_eq]
    exact ⟨sub i ((k i).map_target hb),trivial⟩
  refine {
    c := fun i a => (e i).trans ((k i).prod (l a))
    covers := ?_
    forward := fun i a => (h i a).1
    inverse := fun i a => (h i a).2
    maps := ?_
    projects := ?_
    target := ?_
    fiber := fun i b hb => (eqv i b hb).choose.symm
    inside := ?_
    product := ?_ }
  · intro x
    obtain ⟨i,hx⟩ := A.covers (P.f x)
    obtain ⟨a,ha⟩ := C.covers (e i x).2
    have hi : x ∈ (e i).source := by rw [(he i).source_eq]; exact sub i hx
    refine ⟨i,a,hi,?_,ha⟩
    change (e i x).1 ∈ (k i).source
    rw [(he i).over_base x hi]
    exact hx
  · intro i a x hx
    rw [← (he i).over_base x hx.1]
    exact hx.2.1
  · intro i a x hx
    exact congrArg (k i) ((he i).over_base _ hx.1)
  · intro i a
    ext z
    exact ⟨fun hz => hz.1, fun hz => ⟨hz,mem i z.1 hz.1 _⟩⟩
  · intro i b hb a y hy
    rw [(eqv i b hb).choose_spec.2 y]
    refine ⟨(e i).map_target (mem i b hb y), ?_⟩
    change e i ((e i).symm ((k i).symm b,y)) ∈ ((k i).prod (l a)).source
    rw [(e i).right_inv (mem i b hb y)]
    exact ⟨(k i).map_target hb,hy⟩
  · intro i b hb a y hy
    rw [(eqv i b hb).choose_spec.2 y]
    change ((k i).prod (l a)) (e i ((e i).symm ((k i).symm b,y))) = _
    rw [(e i).right_inv (mem i b hb y)]
    exact Prod.ext ((k i).right_inv hb) rfl

end ProductCoordinates
end NonlinearBKNMorphism.Bochner
