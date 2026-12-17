import ComplexFiberBundle.Geometry.HodgeVariation.MovingTrivialization
import ComplexFiberBundle.Geometry.HodgeVariation.MovingInclusion
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeMarking

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover
open SurfaceMarking SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedPoints
open SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ : Type} {D : CurveDisks X ι} {M : Cover D B κ} {S : Type*} [TopologicalSpace S]
  [ChartedSpace SurfaceMarking.Plane S] {o : SurfaceOrientation S} {m : S ≃ₜ X}

set_option maxHeartbeats 2400000

namespace Embeddings
variable (T : M.Embeddings)


open SurfaceMarking.MarkedClassification

/-- Fiber chart coordinates extend to the second component of the
moving total chart, even when the chosen disk varies with the center. -/
theorem restrict_total (b : T.base) (y : Fiber T.projection b) :
    letI := T.totalCharts
    ∃ h : T.base × X → ℂ, ContMDiffAt 𝓘(ℂ,B × ℂ) 𝓘(ℂ,ℂ) 1 h y.val ∧
      ∀ᶠ z in 𝓝 y, h z.val = chartAt ℂ y z := by
  let _ := T.totalCharts
  let i := M.pick y.val.2
  let u := T.totalChart i
  have hy : y.val ∈ u.source := T.total_mem i y.val (M.pick_mem y.val.2)
  refine ⟨Prod.snd ∘ u,?_,?_⟩
  · have hc : ContDiffAt ℂ 1 (Prod.snd ∘ u ∘ u.symm) (u y.val) := by
      apply contDiffAt_snd.congr_of_eventuallyEq
      filter_upwards [u.open_target.mem_nhds (u.map_source hy)] with z hz
      exact congrArg Prod.snd (u.right_inv hz)
    exact contMDiffAt_iff.mpr ⟨(u.continuousAt hy).snd,hc.contDiffWithinAt⟩
  · refine Eventually.of_forall fun z => ?_
    have he := congrArg Prod.snd (T.total_fiber i b z)
    exact he

/-- In the holomorphic atlas of the moving family, the original
smooth marking is a jointly smooth trivialization with smooth inverse. -/
def regular_mark [CompleteSpace B] (hm : DirectMark o m)
    (hd : ∀ b, DirectMark o (T.marking m b)) :
    letI := T.totalCharts
    RegularMark B (B × ℂ) o (T.marking m) := by
  let _ := T.totalCharts
  exact {
    direct := hd
    smooth := T.total_marking_smooth hm
    ρ := fun z => m.symm z.2
    inverse := T.marking_inverse m
    inverseSmooth := T.total_inverse_smooth hm
    inclusion := T.fiber_inclusion_holomorphic
    restrict := T.restrict_total }

/-- Both the family and the regular marking are obtained on a ball
by shrinking the given system of embeddings. -/
theorem regular_deformation [CompleteSpace B] [Fintype κ] (hm : DirectMark o m) :
    ∃ R : M.Embeddings, R.e = T.e ∧ R.V ⊆ T.V ∧ PathConnectedSpace R.base ∧
      (letI := R.totalCharts
       IsManifold 𝓘(ℂ,B × ℂ) 1 (R.base × X) ∧
       ContMDiff 𝓘(ℂ,B × ℂ) 𝓘(ℂ,B) 1 R.projection ∧
       Nonempty (RegularMark B (B × ℂ) o (R.marking m))) ∧
      (∀ b, ComplexAtlas (Fiber R.projection b)) ∧
      MovingCharts (R.curveFamily m) ∧
      HolomorphicMap (R.includeFiber R.origin) ∧
      HolomorphicMap (R.includeFiber R.origin).symm := by
  obtain ⟨R,he,hs,hp,hc,hf,hd,_,_,_,hmov,h₁,h₂⟩ := T.marked_deformation hm
  exact ⟨R,he,hs,hp,⟨hc.1,hc.2,⟨R.regular_mark hm hd⟩⟩,hf,hmov,h₁,h₂⟩

end Embeddings
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover
end
