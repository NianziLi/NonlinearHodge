import NonlinearBKNMorphism.Geometry.HodgeVariation.TangentDiskForms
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

/-- Local potentials are continuous on the closed disk, smooth inside,
and differentiate to the prescribed tangent-valued form. -/
structure Primitive (a : ↥D.forms) (U : ι → C(↥Disk,ℂ)) : Prop where
  smooth : ∀ i z, z ∈ ball (0:ℂ) 1 → ContDiffAt ℝ ∞ (extend (U i)) z
  deriv : ∀ i z, z ∈ ball (0:ℂ) 1 → dbar (extend (U i)) z 1 = D.localForm a.val i z

def potential (a : ↥D.forms) (i : ι) := solver (D.data a i)

omit [Fintype ι] in
theorem potential_is_primitive (a : ↥D.forms) : D.Primitive a (D.potential a) := by
  have eq (i : ι) (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
      extend (D.potential a i) =ᶠ[𝓝 z] transform cauchyKernel (extend (D.data a i)) :=
    extend_eq_at _ _ (fun _ => rfl) (mem_ball_zero_iff.mp hz)
  have hs (i : ι) (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
      ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (extend (D.data a i)) w := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (a.property i w hw).congr_of_eventuallyEq
      (extend_eq_at _ _ (fun _ => rfl) (mem_ball_zero_iff.mp hw))
  constructor
  · intro i z hz
    exact (transform_smooth (extend_continuous _) (extend_compact _) (hs i z hz)).congr_of_eventuallyEq
      (eq i z hz)
  · intro i z hz
    rw [dbar_congr_germ (eq i z hz)]
    have hq := local_transform (extend_continuous (D.data a i)) (extend_compact _)
      ((hs i z hz).mono (fun _ h => h.of_le (by simp)))
    rw [hq.2,show extend (D.data a i) z = D.data a i ⟨z,ball_subset_closedBall hz⟩ from
      extend_coe _ ⟨z,ball_subset_closedBall hz⟩]
    rfl

variable [T2Space X]

def difference (U : ι → C(↥Disk,ℂ)) : D.tangentAtlas.Cochains := fun p =>
  (U p.1).comp (D.tangentAtlas.source p.1 p.2) -
    D.tangentAtlas.factor p.1 p.2 * (U p.2).comp (D.tangentAtlas.target p.1 p.2)

theorem difference_at (U : ι → C(↥Disk,ℂ)) {i j : ι} {z : ℂ} (hz : z ∈ D.overlap i j) :
    D.tangentAtlas.get i j z (D.difference U) =
      extend (U i) z - D.g i j z * extend (U j) (D.w i j z) := by
  have hw := mem_closedBall_zero_iff.mpr (D.overlap_inner i j hz).le
  rw [D.tangentAtlas.get_mem i j hz,
    show extend (U i) z = U i ⟨z,hz.1⟩ from extend_coe _ ⟨z,hz.1⟩,
    show extend (U j) (D.w i j z) = U j ⟨_,hw⟩ from extend_coe _ ⟨_,hw⟩]
  rfl

theorem primitive_difference {a : ↥D.forms} {U : ι → C(↥Disk,ℂ)}
    (hu : D.Primitive a U) : D.difference U ∈ D.tangentAtlas.cocycles := by
  refine ⟨fun i j => ?_,fun i j k z hj hk => ?_⟩
  · change DifferentiableOn ℂ _ (interior (D.overlap i j))
    intro z hz
    have hz' : z ∈ D.overlap i j := interior_subset hz
    have hi : z ∈ ball (0:ℂ) 1 := by
      rw [← interior_closedBall' (0:ℂ) 1]
      exact interior_mono (show D.overlap i j ⊆ Disk from inter_subset_left) hz
    have hj := mem_ball_zero_iff.mpr (D.overlap_inner i j hz')
    have h₁ := (hu.smooth i z hi).differentiableAt (by simp)
    have h₂ := (hu.smooth j _ hj).differentiableAt (by simp)
    have hg := (D.overlap_g i j hz').differentiableAt
    have hw := (D.overlap_w i j hz').differentiableAt
    have hh := (hg.restrictScalars ℝ).mul (h₂.comp z (hw.restrictScalars ℝ))
    have hd : DifferentiableAt ℂ
        (fun t => extend (U i) t - D.g i j t * extend (U j) (D.w i j t)) z := by
      apply hol_difference (g := fun t => D.g i j t * extend (U j) (D.w i j t)) h₁ hh
      rw [dbar_transport hg hw h₂,hu.deriv i _ hi,hu.deriv j _ hj,D.form_change a.val hz']
    apply DifferentiableAt.differentiableWithinAt
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds hz] with t ht
    exact D.difference_at U (i:=i) (j:=j) (interior_subset ht)
  · change z ∈ D.overlap i j at hj
    change z ∈ D.overlap i k at hk
    obtain ⟨hjk,hw,hg⟩ := D.overlap_triple i j k hj hk
    change D.tangentAtlas.get i j z (D.difference U) -
      D.tangentAtlas.get i k z (D.difference U) +
        D.g i j z * D.tangentAtlas.get j k (D.w i j z) (D.difference U) = 0
    rw [D.difference_at U hj,D.difference_at U hk,D.difference_at U hjk,hw,← hg]
    ring

end CurveDisks

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
