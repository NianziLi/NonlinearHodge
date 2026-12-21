import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianDifferential

/-!
# Product charts and smooth bundle trivializations

Pass between coordinatewise smoothness on every preferred product chart
and smoothness of the two actual maps to and from the product manifold.
-/

open scoped Topology Manifold ContDiff
open Filter Set
open NzLean.DifferentialGeometry.Bundle214

namespace NonlinearBKNMorphism.Subfibrations.Cartesian
noncomputable section

section Product

universe u
variable {B V : Type u} {S Y X : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [TopologicalSpace X] [ChartedSpace (B × V) X]
  {f : X → S} {U : Set S} {e : OpenPartialHomeomorph X (S × Y)}

local notation "IS" => 𝓘(ℝ,B)
local notation "IY" => 𝓘(ℝ,V)
local notation "IX" => 𝓘(ℝ,B × V)

theorem trivialization_smooth (h : SmoothTrivialization (B := B) (V := V) f U e) :
    ContMDiffOn IX ((IS).prod IY) ∞ e e.source ∧
      ContMDiffOn ((IS).prod IY) IX ∞ e.symm e.target := by
  constructor
  · intro x hx
    let s := (e x).1
    let y := (e x).2
    have ha := e.continuousAt hx
    have hm := inter_mem (e.open_source.mem_nhds hx) (inter_mem
      (ha.fst.preimage_mem_nhds ((chartAt B s).open_source.mem_nhds (mem_chart_source _ _)))
      (ha.snd.preimage_mem_nhds ((chartAt V y).open_source.mem_nhds (mem_chart_source _ _))))
    apply ContMDiffAt.contMDiffWithinAt
    rw [contMDiffAt_iff_target]
    exact ⟨ha,(h.forward_smooth s y).contMDiffAt hm⟩
  · intro z hz
    let s := z.1
    let y := z.2
    let d := chartAt B s
    let j := chartAt V y
    let r := (d s,j y)
    have hs : r.1 ∈ d.target := d.map_source (mem_chart_source _ _)
    have hy : r.2 ∈ j.target := j.map_source (mem_chart_source _ _)
    have h₁ := (d.continuousAt_symm hs).comp (x := r) continuousAt_fst
    have h₂ := (j.continuousAt_symm hy).comp (x := r) continuousAt_snd
    have he : (d.symm r.1,j.symm r.2) ∈ e.target := by
      change (d.symm (d s),j.symm (j y)) ∈ e.target
      rw [d.left_inv (mem_chart_source _ _),j.left_inv (mem_chart_source _ _)]
      exact hz
    have hm := inter_mem (continuousAt_fst.preimage_mem_nhds (d.open_target.mem_nhds hs))
      (inter_mem (continuousAt_snd.preimage_mem_nhds (j.open_target.mem_nhds hy))
        ((h₁.prodMk h₂).preimage_mem_nhds (e.open_target.mem_nhds he)))
    apply ContMDiffAt.contMDiffWithinAt
    rw [contMDiffAt_iff_source]
    exact ((h.inverse_smooth s y).contMDiffAt hm).contMDiffWithinAt

variable [IsManifold 𝓘(ℝ,B) ∞ S] [IsManifold 𝓘(ℝ,V) ∞ Y]

theorem trivialization_of_smooth
    (ho : IsOpen U) (hs : e.source = f ⁻¹' U) (ht : e.target = U ×ˢ univ)
    (hp : ∀ x ∈ e.source, (e x).1 = f x)
    (ha : ContMDiffOn IX ((IS).prod IY) ∞ e e.source)
    (hb : ContMDiffOn ((IS).prod IY) IX ∞ e.symm e.target) :
    SmoothTrivialization (B := B) (V := V) f U e := by
  refine ⟨ho,hs,ht,hp,?_,?_⟩
  · intro s y x hx
    have h := ha.contMDiffAt (e.open_source.mem_nhds hx.1)
    have a := (contMDiffOn_chart (I := IS) (x := s) (n := ∞)).contMDiffAt
      ((chartAt B s).open_source.mem_nhds hx.2.1)
    have b := (contMDiffOn_chart (I := IY) (x := y) (n := ∞)).contMDiffAt
      ((chartAt V y).open_source.mem_nhds hx.2.2)
    exact ((a.comp x h.fst).prodMk_space (b.comp x h.snd)).contMDiffWithinAt
  · intro s y z hz
    have h := hb.contMDiffAt (e.open_target.mem_nhds hz.2.2)
    have a := (contMDiffOn_chart_symm (I := IS) (x := s) (n := ∞)).contMDiffAt
      ((chartAt B s).open_target.mem_nhds hz.1)
    have b := (contMDiffOn_chart_symm (I := IY) (x := y) (n := ∞)).contMDiffAt
      ((chartAt V y).open_target.mem_nhds hz.2.1)
    have d : ContMDiffAt IX IS ∞ Prod.fst z := contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
    have j : ContMDiffAt IX IY ∞ Prod.snd z := contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
    exact (h.comp z ((a.comp z d).prodMk (b.comp z j))).contMDiffWithinAt

end Product

/-- Maps from a third manifold are smooth at a point whenever their two
projections are. -/
theorem Smooth.mapAt {D F E G H M X N S : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace M] [ChartedSpace D M] [TopologicalSpace X] [ChartedSpace F X]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N] {I : ModelWithCorners ℝ G H}
    {p : M → S} {f : X → S} [ChartedSpace E (Cartesian p f)]
    (h : Smooth D F E p f) {l : N → Cartesian p f} {y : N}
    (ha : ContMDiffAt I 𝓘(ℝ,D) ∞ («over» p f ∘ l) y)
    (hb : ContMDiffAt I 𝓘(ℝ,F) ∞ (forget p f ∘ l) y) :
    ContMDiffAt I 𝓘(ℝ,E) ∞ l y := by
  obtain ⟨r,hr,he⟩ := h.read (l y)
  rw [contMDiffAt_iff_target]
  refine ⟨?_,?_⟩
  · have h' : Topology.IsInducing (Subtype.val : Cartesian p f → M × X) :=
      Topology.IsInducing.subtypeVal (t := {z : M × X | p z.1 = f z.2})
    apply h'.continuousAt_iff.mpr
    exact ha.continuousAt.prodMk hb.continuousAt
  · change ContMDiffAt I 𝓘(ℝ,E) ∞ (chartAt E (l y) ∘ l) y
    rw [he]
    exact hr.comp (f := fun z => (l z).val) y (ha.prodMk hb)

end
end NonlinearBKNMorphism.Subfibrations.Cartesian
