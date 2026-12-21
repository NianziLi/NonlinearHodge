import NonlinearBKNMorphism.Geometry.HodgeVariation.TangentDiskTransitions
import NonlinearBKNMorphism.Geometry.HodgeVariation.FiniteCohomologyOfDiskTransitions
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

variable [T2Space X]

/-- The compact target core contains a relative neighborhood at each
source point on the support of the target weight. -/
theorem support_neighbor (i k : ι) {z : ℂ} (hz : z ∈ Disk)
    (h : z ∈ tsupport (D.weight i k)) :
    (D.e i).symm ⁻¹' (D.d k).core (3/4) ∈ 𝓝 z := by
  have hm := D.inside_core i k hz h
  have hi : (D.e i).symm z ∈ (D.d k).inner (3/4) :=
    ⟨hm.1,closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 3/4) hm.2⟩
  have hc := (D.e i).continuousAt_symm (D.domain i hz)
  exact hc.preimage_mem_nhds (mem_of_superset (((D.d k).open_inner _).mem_nhds hi)
    (fun _ h' => ⟨h'.1,ball_subset_closedBall h'.2⟩))

theorem support_source (i k : ι) (z : ℂ) (hz : z ∈ Disk)
    (h : z ∈ tsupport (D.weight i k)) : D.overlap i k ∈ 𝓝[Disk] z :=
  inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (D.support_neighbor i k hz h))

theorem support_target (i j k : ι) (z : ℂ) (hj : z ∈ D.overlap i j)
    (h : z ∈ tsupport (D.weight i k)) : D.w i j z ∈ interior (D.overlap j k) := by
  have he : (D.e j).symm (D.w i j z) = (D.e i).symm z := (D.e j).left_inv hj.2.1
  have hl : Disk ∈ 𝓝 (D.w i j z) :=
    closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr (D.overlap_inner i j hj))
  have hm := D.inside_core i k hj.1 h
  have hi : (D.e j).symm (D.w i j z) ∈ (D.d k).inner (3/4) := by
    rw [he]
    exact ⟨hm.1,closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 3/4) hm.2⟩
  have hc := (D.e j).continuousAt_symm (D.domain j (mem_of_mem_nhds hl))
  refine mem_interior_iff_mem_nhds.mpr (inter_mem hl ?_)
  exact hc.preimage_mem_nhds (mem_of_superset (((D.d k).open_inner _).mem_nhds hi)
    (fun _ h' => ⟨h'.1,ball_subset_closedBall h'.2⟩))

/-- Finite transition system for the holomorphic tangent bundle. -/
def tangentAtlas : TrimmedAtlas ι where
  K := D.overlap
  compact := D.overlap_compact
  sub := fun _ _ => inter_subset_left
  w := D.w
  g := D.g
  inner := fun i j _ => D.overlap_inner i j
  hw := fun i j _ => D.overlap_w i j
  hg := fun i j _ => D.overlap_g i j
  triple := fun i j k _ => D.overlap_triple i j k
  χ := D.weight
  smooth := D.smooth
  unity := D.unity
  on_support := D.support_source
  inner_support := D.support_target

theorem common_weights : D.tangentAtlas.SharedWeights := by
  intro i j k z hz
  change z ∈ D.overlap i j at hz
  change D.weight i k z = D.weight j k (D.w i j z)
  have hv := mem_closedBall_zero_iff.mpr (D.overlap_inner i j hz).le
  have he : (D.d j).e.symm (D.w i j z) = (D.d i).e.symm z := (D.e j).left_inv hz.2.1
  rw [weight,weight,outerBump.one_of_mem_closedBall hz.1,outerBump.one_of_mem_closedBall hv,he]

theorem finite_tangent_cohomology : FiniteDimensional ℂ D.tangentAtlas.H1 :=
  D.tangentAtlas.finite_cohomology

end CurveDisks

/-- Any compact complex curve has a finite tangent disk system.
The first cohomology is finite dimensional and every cocycle has a
linear smooth lift on the disks. -/
theorem tangent_disk_system [CompactSpace X] [T2Space X] (h : ComplexAtlas X) :
    ∃ n, ∃ D : CurveDisks X (Fin n), D.tangentAtlas.SharedWeights ∧
      FiniteDimensional ℂ D.tangentAtlas.H1 ∧
      ∃ A : Fin n → ↥D.tangentAtlas.cocycles →L[ℂ] C(↥Disk,ℂ),
        (∀ u i, ContDiffOn ℝ ∞ (fun z => lookup (A i) z u) (ball (0:ℂ) 1)) ∧
        ∀ u i j z, z ∈ D.overlap i j →
          lookup (A i) z u - D.g i j z * lookup (A j) (D.w i j z) u =
            D.tangentAtlas.get i j z u.val := by
  obtain ⟨n,⟨D⟩⟩ := exists_curve_disks h
  exact ⟨n,D,D.common_weights,D.finite_tangent_cohomology,
    (D.tangentAtlas.disk_cohomology D.common_weights).1⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
