import NonlinearBKNMorphism.Geometry.HodgeVariation.KernelTangentField
import NonlinearBKNMorphism.Geometry.HodgeVariation.TangentDiskSystem
import NonlinearBKNMorphism.Geometry.HodgeVariation.NoInfinitesimalAutomorphisms
import NonlinearBKNMorphism.Geometry.HodgeVariation.AnalyticMarkingRigidity

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

open SurfaceMarking
set_option maxHeartbeats 2400000

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type} [Fintype ι]

namespace CurveDisks
variable (D : CurveDisks X ι)
open SurfaceMarking.MarkedOrbit


variable [CompactSpace X] [T2Space X] [PreconnectedSpace X]

theorem kernel_zero (h : ComplexAtlas X) (hg : GeometricGenusAtLeastTwo X)
    {u : ι → DiskAlgebra} (hu : D.tangentAtlas.delta u = 0) (i : ι) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    eval z (u i) = 0 := by
  have hv := D.field_holomorphic h hu
  have hopen : EqOn (extend (u i).val) (fun _ => (0:ℂ)) (ball 0 1) := by
    intro t ht
    have ht' : t ∈ Disk := ball_subset_closedBall ht
    have hm := D.domain i ht'
    let x := (D.e i).symm t
    have hi : x ∈ (D.d i).core 1 := by
      refine ⟨(D.e i).map_target hm,?_⟩
      change D.e i ((D.e i).symm t) ∈ Disk
      rwa [(D.e i).right_inv hm]
    have ha := mem_chart_source ℂ x
    have he := field_zero hg hv x x ha
    rw [D.field_local h hu ha hi] at he
    have hn : coef (D.e i) (chartAt ℂ x) x * coef (chartAt ℂ x) (D.e i) x = 1 :=
      (coef_comp ha (show x ∈ (D.e i).source from hi.1)
        ((D.d i).from_chart h hi.1 ha) ((D.d i).to_chart h hi.1 ha)).trans
        (coef_id (show x ∈ (D.e i).source from hi.1))
    have hne : coef (chartAt ℂ x) (D.e i) x ≠ 0 := right_ne_zero_of_mul
      (hn.trans_ne one_ne_zero)
    have val := (mul_eq_zero.mp he).resolve_left hne
    rw [show D.e i x = t from (D.e i).right_inv hm,eval_mem ht'] at val
    exact (extend_coe _ ⟨t,ht'⟩).trans val
  have he := hopen.closure (extend_continuous _) continuous_const
  rw [closure_ball _ one_ne_zero] at he
  have hmem : z ∈ Disk := mem_closedBall_zero_iff.mpr hz
  rw [eval_mem hmem]
  exact (extend_coe _ ⟨z,hmem⟩).symm.trans (he hmem)

/-- Every element of the disk algebra kernel would glue to a
global holomorphic vector field. There is no such nonzero field. -/
theorem delta_injective (h : ComplexAtlas X) (hg : GeometricGenusAtLeastTwo X) :
    Function.Injective D.tangentAtlas.delta := by
  apply (LinearMap.ker_eq_bot (f := D.tangentAtlas.delta.toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  funext i
  apply Subtype.ext
  ext z
  have he := D.kernel_zero h hg hu i z (mem_closedBall_zero_iff.mp z.property)
  rw [eval_mem z.property] at he
  exact he

end CurveDisks

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
