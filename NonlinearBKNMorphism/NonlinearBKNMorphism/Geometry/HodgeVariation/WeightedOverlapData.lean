import NonlinearBKNMorphism.Geometry.HodgeVariation.CombineDiskPatches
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


/-- One row of local data on a closed subdisk or a collar piece.
Only values near the support of the cutoff enter the construction. -/
structure Piece (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  χ : ℂ → ℂ
  smooth : ContDiff ℝ ∞ χ
  data : ℂ → E →L[ℂ] ℂ
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Disk, z ∈ tsupport χ → ‖data z‖ ≤ M
  cont : ∀ u z, z ∈ Disk → z ∈ tsupport χ →
    ContinuousWithinAt (fun t => data t u) Disk z
  hol : ∀ u z, ‖z‖ < 1 → z ∈ tsupport χ → AnalyticAt ℂ (fun t => data t u) z

namespace Piece
variable (P : Piece E)

def weight (f : ℂ → ℂ) (hf : Continuous f) (hs : tsupport f ⊆ tsupport P.χ)
    (u : E) : C(↥Disk,ℂ) :=
  ⟨fun z => P.data z u * f z,by
    apply (continuousOn_iff_continuous_domRestrict (f := fun z => P.data z u * f z)).mp
    intro z hz
    by_cases h : z ∈ tsupport P.χ
    · exact (P.cont u z hz h).mul hf.continuousWithinAt
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hs z) h)] with z' hz'
    simp [hz']⟩

theorem bounded_weight (f : ℂ → ℂ) (hf : Continuous f) (hs : tsupport f ⊆ tsupport P.χ) :
    ∃ C : ℝ, ∀ u, ‖P.weight f hf hs u‖ ≤ C * ‖u‖ := by
  obtain ⟨N,hN⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨M,hM,hM'⟩ := P.bound
  refine ⟨M * |N|,fun u => (ContinuousMap.norm_le _ (by positivity)).mpr ?_⟩
  intro z
  change ‖P.data z u * f z‖ ≤ _
  rw [norm_mul]
  by_cases hz : z.val ∈ tsupport P.χ
  · rw [mul_right_comm M]
    exact mul_le_mul ((P.data z).le_opNorm u |>.trans
      (mul_le_mul_of_nonneg_right (hM' z.val z.property hz) (norm_nonneg _)))
      ((hN _ z.property).trans (le_abs_self _)) (norm_nonneg _) (by positivity)
  rw [image_eq_zero_of_notMem_tsupport (mt (@hs z.val) hz),norm_zero,mul_zero]
  positivity

def weighted (f : ℂ → ℂ) (hf : Continuous f) (hs : tsupport f ⊆ tsupport P.χ) :
    E →L[ℂ] C(↥Disk,ℂ) :=
  LinearMap.mkContinuousOfExistsBound
    ({ toFun := P.weight f hf hs
       map_add' := by
         intro u v
         ext z
         change P.data z (u+v) * f z = P.data z u * f z + P.data z v * f z
         rw [map_add,add_mul]
       map_smul' := by
         intro c u
         ext z
         change P.data z (c • u) * f z = c • (P.data z u * f z)
         rw [map_smul,smul_mul_assoc] } : E →ₗ[ℂ] C(↥Disk,ℂ))
    (P.bounded_weight f hf hs)

def qχ (z : ℂ) := dbar P.χ z 1

theorem smooth_qχ : ContDiff ℝ 1 P.qχ := by
  have h : ContDiff ℝ 1 (fderiv ℝ P.χ) := P.smooth.fderiv_right (by simp)
  unfold qχ dbar
  simp only [antiPart_apply,smul_eq_mul]
  exact contDiff_const.mul ((h.clm_apply contDiff_const).add
    (contDiff_const.mul (h.clm_apply contDiff_const)))

theorem support_qχ : tsupport P.qχ ⊆ tsupport P.χ := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro z hz
  by_contra h
  have hdn : z ∉ tsupport (fderiv ℝ P.χ) := fun ht => h (tsupport_fderiv_subset ℝ ht)
  have hd : fderiv ℝ P.χ z = 0 := image_eq_zero_of_notMem_tsupport hdn
  apply hz
  simp only [qχ,dbar,hd,antiPart_apply,zero_apply,smul_zero,add_zero]

end Piece

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
