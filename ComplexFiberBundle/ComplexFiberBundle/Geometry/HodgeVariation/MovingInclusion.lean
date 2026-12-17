import ComplexFiberBundle.Geometry.HodgeVariation.MovingTotal

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover
open SurfaceMarking SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedPoints
open SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ : Type} {D : CurveDisks X ι} {M : Cover D B κ} {S : Type*} [TopologicalSpace S]

set_option maxHeartbeats 2400000

namespace Embeddings
variable (T : M.Embeddings)

/-- In the moving total coordinates the actual inclusion of a level set is
exactly the inclusion of a slice, expressed using its chosen fiber chart. -/
theorem total_fiber (i : κ) (b : T.base) (x : Fiber T.projection b) :
    T.totalChart i x.val = (b.val,T.fiberChart i b x) := by
  have h : x.val.1 = b := x.property
  change T.chart i (x.val.1.val,x.val.2) = _
  rw [h]
  exact (T.chart_pair i b.val x.val.2).symm

theorem fiber_inclusion_holomorphic (b : T.base) :
    letI := T.totalCharts
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,B × ℂ) 1
      (Subtype.val : Fiber T.projection b → T.base × X) := by
  let _ := T.totalCharts
  intro x
  let i := M.pick x.val.2
  let e := T.fiberChart i b
  have h : ContDiffAt ℂ 1 (T.totalChart i ∘ Subtype.val ∘ e.symm) (e x) := by
    have hf : ContDiffAt ℂ 1 (fun z : ℂ => (b.val,z)) (e x) := contDiffAt_const.prodMk contDiffAt_id
    apply hf.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds (e.map_source (show x ∈ e.source from M.pick_mem _))]
      with z hz
    exact (T.total_fiber i b (e.symm z)).trans (congrArg (Prod.mk b.val) (e.right_inv hz))
  exact contMDiffAt_iff.mpr ⟨continuous_subtype_val.continuousAt,h.contDiffWithinAt⟩

end Embeddings
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover
end
