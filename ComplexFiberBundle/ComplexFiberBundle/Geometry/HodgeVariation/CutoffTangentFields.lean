import ComplexFiberBundle.Geometry.HodgeVariation.TangentLocalCutoffs
import ComplexFiberBundle.Geometry.HodgeVariation.CurveDolbeaultClasses
import ComplexFiberBundle.Geometry.HodgeVariation.DisjointClassRepresentatives
import ComplexFiberBundle.Cohomology.Dolbeault.DolbeaultKernelCriterion
import ComplexFiberBundle.Geometry.PeriodMaps.DiskAlgebraEstimate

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

def cutoffField (j : ι) (θ : X → ℂ) (f : ℂ → ℂ) (i : ι) (z : ℂ) :=
  θ ((D.e i).symm z) * (D.g i j z * f (D.w i j z))

omit [Fintype ι] in
theorem cutoffField_smooth {j : ι} {θ : X → ℂ} {f : ℂ → ℂ} (h : D.Cutoff j θ)
    (hf : ∀ t ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ f t) (i : ι) {z : ℂ}
    (hi : z ∈ (D.e i).target) : ContDiffAt ℝ ∞ (D.cutoffField j θ f i) z := by
  by_cases hs : (D.e i).symm z ∈ tsupport θ
  · have hj := h.small hs
    have hw := D.analytic i j ((D.e i).map_target hi) hj.1
    rw [(D.e i).right_inv hi] at hw
    have hg : AnalyticAt ℂ (D.g i j) z :=
      (D.analytic j i hj.1 ((D.e i).map_target hi)).deriv.comp (f := D.w i j) hw
    exact (h.smooth i z hi).mul ((hg.contDiffAt.restrict_scalars ℝ).mul
      ((hf (D.w i j z) hj.2).comp z (hw.contDiffAt.restrict_scalars ℝ)))
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [((D.e i).continuousAt_symm hi).eventually
    (notMem_tsupport_iff_eventuallyEq.mp hs)] with y hy
  simp [cutoffField,hy]

def cutVector {j : ι} {θ : X → ℂ} {f : ℂ → ℂ} (h : D.Cutoff j θ)
    (hf : ∀ t ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ f t) (i : ι) : C(↥Disk,ℂ) :=
  ⟨fun z => D.cutoffField j θ f i z,continuousOn_iff_continuous_domRestrict.mp
    fun _ hz => (D.cutoffField_smooth h hf i (D.domain i hz)).continuousAt.continuousWithinAt⟩

variable {j : ι} {θ : X → ℂ} {f : ℂ → ℂ} (h : D.Cutoff j θ)
    (hf : ∀ t ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ f t)

omit [Fintype ι] in
theorem cut_agrees (i : ι) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    extend (D.cutVector h hf i) =ᶠ[𝓝 z] D.cutoffField j θ f i :=
  extend_eq_at _ _ (fun _ => rfl) (mem_ball_zero_iff.mp hz)

omit [Fintype ι] in
theorem cut_smooth : SmoothInside (D.cutVector h hf) :=
  fun i _ hz => (D.cutoffField_smooth h hf i (D.domain i (ball_subset_closedBall hz))).congr_of_eventuallyEq
    (D.cut_agrees h hf i hz)

theorem cut_zero [T2Space X] : D.difference (D.cutVector h hf) = 0 := by
  apply D.cochain_ext
  intro i k z hz
  have hk : (D.e i).symm z ∈ (D.e k).source := hz.2.1
  have he : (D.e k).symm (D.w i k z) = (D.e i).symm z := (D.e k).left_inv hk
  rw [D.difference_at _ hz,map_zero]
  have hw := mem_closedBall_zero_iff.mpr (D.overlap_inner i k hz).le
  rw [show extend (D.cutVector h hf i) z = D.cutoffField j θ f i z from extend_coe _ ⟨z,hz.1⟩,
    show extend (D.cutVector h hf k) (D.w i k z) = D.cutoffField j θ f k (D.w i k z) from
      extend_coe _ ⟨_,hw⟩]
  unfold cutoffField g
  rw [he,show D.w k j (D.w i k z) = D.w i j z from congrArg (D.e j) he]
  by_cases hs : (D.e i).symm z ∈ tsupport θ
  · rw [← D.frame_comp i k j ((D.e i).map_target (D.domain i hz.1)) hk (h.small hs).1]
    ring
  simp [image_eq_zero_of_notMem_tsupport hs]

end CurveDisks

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
