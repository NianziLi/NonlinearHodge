import NonlinearBKNMorphism.Geometry.HodgeVariation.TangentDolbeaultClass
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

omit [Fintype ι] in
theorem center_overlap (i : ι) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    z ∈ interior (D.overlap i (D.index ((D.e i).symm z))) := by
  let x := (D.e i).symm z
  let j := D.index x
  have ht := (D.e i).continuousAt_symm (D.domain i (ball_subset_closedBall hz))
  have hj : x ∈ (D.d j).inner (3/4) := by
    refine ⟨(D.center x).1,?_⟩
    exact ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 3/4)
      (show D.e j x ∈ ball (0:ℂ) (1/4) from (D.center x).2)
  apply mem_interior_iff_mem_nhds.mpr
  exact inter_mem (closedBall_mem_nhds_of_mem hz)
    (ht.preimage_mem_nhds (mem_of_superset (((D.d j).open_inner _).mem_nhds hj)
      (fun _ h => ⟨h.1,ball_subset_closedBall h.2⟩)))

def induced (U : ι → C(↥Disk,ℂ)) (x : X) :=
  dbar (extend (U (D.index x))) (D.e (D.index x) x) 1

variable [T2Space X]

def SmoothInside (U : ι → C(↥Disk,ℂ)) : Prop :=
  ∀ i z, z ∈ ball (0:ℂ) 1 → ContDiffAt ℝ ∞ (extend (U i)) z

theorem induced_eq {U : ι → C(↥Disk,ℂ)} (hs : SmoothInside U)
    (hu : D.difference U ∈ D.tangentAtlas.cocycles) (i : ι) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    dbar (extend (U i)) z 1 = D.localForm (D.induced U) i z := by
  let x := (D.e i).symm z
  let j := D.index x
  have ht : z ∈ interior (D.overlap i j) := D.center_overlap i hz
  have hz' : z ∈ D.overlap i j := interior_subset ht
  have hd : DifferentiableAt ℂ
      (fun t => extend (U i) t - D.g i j t * extend (U j) (D.w i j t)) z := by
    apply ((hu.1 i j).differentiableAt (isOpen_interior.mem_nhds ht)).congr_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds ht] with t ht'
    exact (D.difference_at U (i:=i) (j:=j) (interior_subset ht')).symm
  have hi := (hs i z hz).differentiableAt (by simp)
  have hh := dbar_sub_holomorphic hi hd
  simp only [sub_sub_cancel] at hh
  have hj := (hs j _ (mem_ball_zero_iff.mpr (D.overlap_inner i j hz'))).differentiableAt (by simp)
  have htr := dbar_transport (D.overlap_g i j hz').differentiableAt
    (D.overlap_w i j hz').differentiableAt hj
  change _ = D.twist i j ((D.e i).symm z) * dbar (extend (U j)) (D.w i j z) 1
  rw [D.jacobian (D.domain i hz'.1),← htr,hh]

theorem induced_mem {U : ι → C(↥Disk,ℂ)} (hs : SmoothInside U)
    (hu : D.difference U ∈ D.tangentAtlas.cocycles) : D.induced U ∈ D.forms := by
  intro i z hz
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (extend (U i))) z :=
    (hs i z hz).fderiv_right (by simp)
  have ht : ContDiffAt ℝ ∞ (fun t => dbar (extend (U i)) t 1) z := by
    simp only [dbar,antiPart_apply,smul_eq_mul]
    exact contDiffAt_const.mul ((hd.clm_apply contDiffAt_const).add
      (contDiffAt_const.mul (hd.clm_apply contDiffAt_const)))
  apply ht.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hz] with t ht'
  exact (D.induced_eq hs hu i ht').symm

theorem induced_class {U : ι → C(↥Disk,ℂ)} (hs : SmoothInside U)
    (hu : D.difference U ∈ D.tangentAtlas.cocycles) :
    D.classMap ⟨D.induced U,D.induced_mem hs hu⟩ = D.project ⟨D.difference U,hu⟩ :=
  D.class_eq (U := U) (a := ⟨_,D.induced_mem hs hu⟩)
    ⟨hs,fun i _ hz => D.induced_eq hs hu i hz⟩

end CurveDisks

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
