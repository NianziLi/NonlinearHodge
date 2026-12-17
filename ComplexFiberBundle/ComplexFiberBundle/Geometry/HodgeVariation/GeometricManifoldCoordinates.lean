import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonTopology
import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleHolomorphicInverse

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
universe u v w
variable {X : Type u} [TopologicalSpace X] {Y : Type v}
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {forget : X → Y} {r : Plots Y} {x y : X}

/-- Coordinates on the smooth part of an actual family quotient.
The map forget is the identity for the smooth marked Dolbeault family
and subtype inclusion for the de Rham smooth part. -/
structure Center (forget : X → Y) (r : Plots Y)
    (E : Type w) [NormedAddCommGroup E] [NormedSpace ℂ E] (x : X) where
  chart : GeometricChart r
  realize : chart.D.Pts → X
  geometry : ∀ z, forget (realize z) = chart.c z
  embed : Topology.IsOpenEmbedding realize
  center : chart.D.Pts
  value : realize center = x
  model : Coord chart.D.dim ≃L[ℂ] E

namespace Center
variable (a : Center forget r E x)

def place (p : a.chart.D.Pts) : E := a.model p.val

theorem place_open : Topology.IsOpenEmbedding a.place :=
  a.model.toHomeomorph.isOpenEmbedding.comp a.chart.openD.isOpenEmbedding_subtypeVal

def coord : OpenPartialHomeomorph X E := by
  let _ : Nonempty a.chart.D.Pts := ⟨a.center⟩
  exact (a.embed.toOpenPartialHomeomorph a.realize).symm.trans
    (a.place_open.toOpenPartialHomeomorph a.place)

theorem source : a.coord.source = range a.realize := by
  let _ : Nonempty a.chart.D.Pts := ⟨a.center⟩
  simp [coord]

theorem target : a.coord.target = range a.place := by
  let _ : Nonempty a.chart.D.Pts := ⟨a.center⟩
  simp [coord]

theorem coord_apply (p : a.chart.D.Pts) : a.coord (a.realize p) = a.model p.val := by
  let _ : Nonempty a.chart.D.Pts := ⟨a.center⟩
  unfold coord
  rw [OpenPartialHomeomorph.trans_apply,a.embed.toOpenPartialHomeomorph_left_inv]
  rfl

theorem inv_apply (p : a.chart.D.Pts) : a.coord.symm (a.model p.val) = a.realize p := by
  rw [← a.coord_apply]
  exact a.coord.left_inv (a.source.symm ▸ mem_range_self p)

theorem mem : x ∈ a.coord.source := by
  rw [a.source]
  exact ⟨a.center,a.value⟩

theorem at_center : a.coord x = a.model a.center.val :=
  (congrArg a.coord a.value).symm.trans (a.coord_apply a.center)

theorem overlap_formula (b : Center forget r E y)
    {z : E} (hz : z ∈ (a.coord.symm.trans b.coord).source) :
    a.model.symm z ∈ a.chart.overlap b.chart ∧
    (a.coord.symm.trans b.coord) z =
      b.model (a.chart.transition b.chart (a.model.symm z)) := by
  have h₁ : z ∈ a.coord.target := hz.1
  have h₂ : a.coord.symm z ∈ b.coord.source := hz.2
  rw [a.target] at h₁
  obtain ⟨p,rfl⟩ := h₁
  change a.coord.symm (a.model p.val) ∈ b.coord.source at h₂
  rw [a.inv_apply,b.source] at h₂
  obtain ⟨q,hq⟩ := h₂
  have e : a.chart.c p = b.chart.c q :=
    (a.geometry p).symm.trans ((congrArg forget hq.symm).trans (b.geometry q))
  unfold place
  rw [a.model.symm_apply_apply]
  refine ⟨⟨p,⟨q,e.symm⟩,rfl⟩,?_⟩
  rw [OpenPartialHomeomorph.trans_apply,a.inv_apply,← hq,b.coord_apply,
    a.chart.transition_apply b.chart p q e]

theorem compatible (b : Center forget r E y) (hr : ParamStable r)
    {z : E} (hz : z ∈ (a.coord.symm.trans b.coord).source) :
    DifferentiableAt ℂ (a.coord.symm.trans b.coord) z := by
  have hd := a.chart.differentiableAt_transition b.chart hr ((a.overlap_formula b hz).1)
  have hf := b.model.differentiableAt.comp z (hd.comp z a.model.symm.differentiableAt)
  exact hf.congr_of_eventuallyEq (((a.coord.symm.trans b.coord).open_source.eventually_mem hz).mono
    fun _ h => (a.overlap_formula b h).2)

end Center
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end