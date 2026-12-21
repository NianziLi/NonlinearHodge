import NonlinearBKNMorphism.Geometry.HodgeVariation.DiskFormDescent
import NonlinearBKNMorphism.Geometry.HodgeVariation.TangentDiskParameters
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Geometry.PeriodMaps.DiskAlgebraEstimate

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

open LocalDolbeault
set_option maxHeartbeats 2400000


variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type} [Fintype ι]

namespace CurveDisks
variable (D : CurveDisks X ι)

variable [T2Space X]

theorem classMap_surjective : Function.Surjective D.classMap := by
  intro c
  obtain ⟨r,hr⟩ := (LinearMap.range D.tangentAtlas.delta.toLinearMap).mkQ_surjective c
  obtain ⟨A,hA,he⟩ := (D.tangentAtlas.disk_cohomology D.common_weights).1
  let U := fun i => A i r
  have hs : SmoothInside U := by
    intro i z hz
    apply ((hA r i).contDiffAt (isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hz] with t ht
    rw [lookup_mem _ (ball_subset_closedBall ht)]
    exact extend_coe _ ⟨t,ball_subset_closedBall ht⟩
  have hd : D.difference U = r.val := by
    apply D.cochain_ext
    intro i j z hz
    have hw := mem_closedBall_zero_iff.mpr (D.overlap_inner i j hz).le
    rw [D.difference_at _ hz,← he r i j z hz,lookup_mem _ hz.1,lookup_mem _ (show D.tangentAtlas.w i j z ∈ Disk from hw),
      show extend (U i) z = U i ⟨z,hz.1⟩ from extend_coe _ ⟨z,hz.1⟩,
      show extend (U j) (D.w i j z) = U j ⟨_,hw⟩ from extend_coe _ ⟨_,hw⟩]
    rfl
  have hu : D.difference U ∈ D.tangentAtlas.cocycles := hd.symm ▸ r.property
  refine ⟨⟨_,D.induced_mem hs hu⟩,?_⟩
  rw [D.induced_class hs hu,show (⟨D.difference U,hu⟩ : ↥D.tangentAtlas.cocycles) = r from
    Subtype.ext hd]
  exact hr

/-- Explicit Dolbeault-to-disk comparison. Any collection of smooth
potentials computes the same class and every class occurs. -/
theorem dolbeault_class_map :
    Function.Surjective D.classMap ∧
    (∀ a, D.Primitive a (D.potential a)) ∧
    ∀ (a : ↥D.forms) (U : ι → C(↥Disk,ℂ)) (h : D.Primitive a U),
      D.classMap a = D.project (D.cocycle h) :=
  ⟨D.classMap_surjective,D.potential_is_primitive,fun _ _ h => D.class_eq h⟩

end CurveDisks

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
