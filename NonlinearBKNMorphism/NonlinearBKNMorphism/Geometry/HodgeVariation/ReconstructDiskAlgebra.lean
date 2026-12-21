import NonlinearBKNMorphism.Geometry.HodgeVariation.WeightedOverlapData
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Geometry.PeriodMaps.DiskAlgebraEstimate

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix


open LocalDolbeault


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]



namespace Piece
variable (P : Piece E)

def a : E →L[ℂ] C(↥Disk,ℂ) := P.weighted P.χ P.smooth.continuous (Subset.refl _)
def b : E →L[ℂ] C(↥Disk,ℂ) := P.weighted P.qχ P.smooth_qχ.continuous P.support_qχ

theorem smooth_weight (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (hs : tsupport f ⊆ tsupport P.χ)
    (u : E) {z : ℂ} (hz : ‖z‖ < 1) :
    ContDiffAt ℝ 1 (fun t => P.data t u * f t) z := by
  by_cases h : z ∈ tsupport P.χ
  · have hr : ContDiffAt ℂ 1 (fun t => P.data t u) z := (P.hol u z hz h).contDiffAt
    exact (hr.restrict_scalars ℝ).mul hf.contDiffAt
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hs z) h)] with x hx
  simp [hx]

theorem dolbeault (u : E) {z : ℂ} (hz : ‖z‖ < 1) :
    dbar (fun t => P.data t u * P.χ t) z 1 = P.data z u * P.qχ z := by
  by_cases h : z ∈ tsupport P.χ
  · have hd : DifferentiableAt ℂ
        (fun t => ContinuousLinearMap.mul ℂ ℂ (P.data t u)) z :=
      (ContinuousLinearMap.mul ℂ ℂ).differentiableAt.comp z
        (P.hol u z hz h).differentiableAt
    exact dbar_frame hd (P.smooth.differentiable (by simp) z) 1
  have he : (fun t => P.data t u * P.χ t) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with t ht
    simp [ht]
  have h' : z ∉ tsupport P.qχ := fun hx => h (P.support_qχ hx)
  rw [dbar_congr_germ he,dbar_eq_zero_of_differentiableAt (differentiableAt_const _),
    image_eq_zero_of_notMem_tsupport h',mul_zero]
  rfl

def patch : Patching E where
  A := P.a
  B := P.b
  smooth := by
    intro u z hz
    have hχ : ContDiff ℝ 1 P.χ := P.smooth.of_le (by simp)
    exact ⟨((P.smooth_weight P.χ hχ (Subset.refl _) u hz).differentiableAt one_ne_zero).congr_of_eventuallyEq
      (extend_eq_at _ _ (fun _ => rfl) hz),
      (P.smooth_weight P.qχ P.smooth_qχ P.support_qχ u hz).congr_of_eventuallyEq
      (extend_eq_at _ _ (fun _ => rfl) hz)⟩
  deriv := by
    intro u z hz
    have ha := extend_eq_at (P.a u) (fun t => P.data t u * P.χ t) (fun _ => rfl) hz
    have hb := extend_eq_at (P.b u) (fun t => P.data t u * P.qχ t) (fun _ => rfl) hz
    rw [dbar_congr_germ ha,P.dolbeault u hz,hb.self_of_nhds]
end Piece

/-- Bounded linear reconstruction on a finite cover of the closed
disk. The only regularity required of the row evaluations is
continuity on the disk near their respective weights and holomorphy
in the interior. No compatibility of different rows is assumed when
constructing the operator. -/
theorem reconstruct {ι : Type*} [Fintype ι] (P : ι → Piece E)
    (hu : ∀ z ∈ Disk, ∑ i, (P i).χ z = 1) :
    ∃ T : E →L[ℂ] DiskAlgebra, ∀ (u : E) (v : DiskAlgebra),
      (∀ i z, z ∈ Disk → z ∈ tsupport (P i).χ → (P i).data z u = eval z v) →
      T u = v := by
  obtain ⟨Q,hQ⟩ := Patching.family (fun i => (P i).patch) Finset.univ
  refine ⟨Q.project,fun u v h => Q.recovers ?_⟩
  rw [hQ]
  ext z
  rw [sum_apply, ContinuousMap.sum_apply]
  calc
    ∑ i, ((P i).patch.A u) z = ∑ i, v.val z * (P i).χ z := by
      apply Finset.sum_congr rfl
      intro i _
      change (P i).data z u * (P i).χ z = _
      by_cases hi : z.val ∈ tsupport (P i).χ
      · rw [h i _ z.property hi,eval_mem z.property]
      · rw [image_eq_zero_of_notMem_tsupport hi,mul_zero,mul_zero]
    _ = v.val z := by rw [← Finset.mul_sum,hu _ z.property,mul_one]

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
