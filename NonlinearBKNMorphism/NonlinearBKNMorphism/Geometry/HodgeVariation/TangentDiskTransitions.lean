import NonlinearBKNMorphism.Geometry.HodgeVariation.CurveDiskWeights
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

def e (i : ι) := (D.d i).e
def w (i j : ι) : ℂ → ℂ := D.e j ∘ (D.e i).symm
def frame (i j : ι) (x : X) := deriv (D.w j i) (D.e j x)
def g (i j : ι) (z : ℂ) := D.frame i j ((D.e i).symm z)
def overlap (i j : ι) := Disk ∩ (D.e i).symm ⁻¹' (D.d j).core (3/4)

omit [Fintype ι] in
theorem domain (i : ι) : Disk ⊆ (D.e i).target := (D.d i).domain

omit [Fintype ι] in
theorem analytic (i j : ι) {x : X} (hi : x ∈ (D.e i).source) (hj : x ∈ (D.e j).source) :
    AnalyticAt ℂ (D.w i j) (D.e i x) := (D.d i).transition (D.d j) hi hj

omit [Fintype ι] in
theorem frame_comp (i j k : ι) {x : X} (hi : x ∈ (D.e i).source)
    (hj : x ∈ (D.e j).source) (hk : x ∈ (D.e k).source) :
    D.frame i j x * D.frame j k x = D.frame i k x := by
  have he : D.w k j (D.e k x) = D.e j x := congrArg (D.e j) ((D.e k).left_inv hk)
  have hd : DifferentiableAt ℂ (D.w j i) (D.w k j (D.e k x)) := by
    rw [he]
    exact (D.analytic j i hj hi).differentiableAt
  have ht : D.w j i ∘ D.w k j =ᶠ[𝓝 (D.e k x)] D.w k i := by
    have ho : (D.e j).source ∈ 𝓝 ((D.e k).symm (D.e k x)) := by
      rw [(D.e k).left_inv hk]
      exact (D.e j).open_source.mem_nhds hj
    filter_upwards [((D.e k).continuousAt_symm ((D.e k).map_source hk)).preimage_mem_nhds ho]
      with z hz
    exact congrArg (D.e i) ((D.e j).left_inv hz)
  have h := ht.deriv_eq
  rw [deriv_comp _ hd (D.analytic k j hk hj).differentiableAt,he] at h
  exact h

omit [Fintype ι] in
theorem frame_self (i : ι) {x : X} (hi : x ∈ (D.e i).source) :
    D.frame i i x = 1 := by
  have ht : D.w i i =ᶠ[𝓝 (D.e i x)] id := by
    filter_upwards [(D.e i).open_target.mem_nhds ((D.e i).map_source hi)] with z hz
    exact (D.e i).right_inv hz
  exact ht.deriv_eq.trans (deriv_id _)

omit [Fintype ι] in
theorem inverse_frame (i j : ι) {x : X} (hi : x ∈ (D.e i).source)
    (hj : x ∈ (D.e j).source) : D.frame i j x * D.frame j i x = 1 :=
  (D.frame_comp i j i hi hj hi).trans (D.frame_self i hi)

omit [Fintype ι] in
theorem overlap_compact [T2Space X] (i j : ι) : IsCompact (D.overlap i j) := by
  apply (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset _ inter_subset_left
  exact ((D.e i).symm.continuousOn.mono (D.domain i)).preimage_isClosed_of_isClosed
    isClosed_closedBall ((D.d j).compact_core (by norm_num : (3:ℝ)/4 ≤ 2)).isClosed

omit [Fintype ι] in
theorem overlap_inner (i j : ι) {z : ℂ} (hz : z ∈ D.overlap i j) :
    ‖D.w i j z‖ < 1 :=
  lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz.2.2) (by norm_num : (3:ℝ)/4 < 1)

omit [Fintype ι] in
theorem overlap_w (i j : ι) {z : ℂ} (hz : z ∈ D.overlap i j) :
    AnalyticAt ℂ (D.w i j) z := by
  have ht := D.domain i hz.1
  have h := D.analytic i j ((D.e i).map_target ht) hz.2.1
  rwa [(D.e i).right_inv ht] at h

omit [Fintype ι] in
theorem overlap_g (i j : ι) {z : ℂ} (hz : z ∈ D.overlap i j) :
    AnalyticAt ℂ (D.g i j) z :=
  (D.analytic j i hz.2.1 ((D.e i).map_target (D.domain i hz.1))).deriv.comp
    (f := D.w i j) (D.overlap_w i j hz)

omit [Fintype ι] in
theorem overlap_triple (i j k : ι) {z : ℂ} (hj : z ∈ D.overlap i j)
    (hk : z ∈ D.overlap i k) :
    D.w i j z ∈ D.overlap j k ∧ D.w j k (D.w i j z) = D.w i k z ∧
      D.g i j z * D.g j k (D.w i j z) = D.g i k z := by
  have he : (D.e j).symm (D.w i j z) = (D.e i).symm z := (D.e j).left_inv hj.2.1
  refine ⟨⟨mem_closedBall_zero_iff.mpr (D.overlap_inner i j hj).le,?_⟩,
    congrArg (D.e k) he,?_⟩
  · change (D.e j).symm (D.w i j z) ∈ (D.d k).core (3/4)
    rw [he]
    exact hk.2
  · unfold g
    rw [he]
    exact D.frame_comp i j k ((D.e i).map_target (D.domain i hj.1)) hj.2.1 hk.2.1

end CurveDisks

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
