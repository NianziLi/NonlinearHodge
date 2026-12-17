import Mathlib
import ComplexFiberBundle.Geometry.HodgeVariation.BlockSection
noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Split the total derivative into its complex parameter part and real
fiber part before adjoining the identity on the base. -/
theorem projection_derivative {π : B × E → ℂ} {q : B × E}
    (hd : DifferentiableAt ℝ π q) (hp : DifferentiableAt ℂ (fun b => π (b,q.2)) q.1)
    (v : B × E) :
    fderiv ℝ (fun r => (π r,r.1)) q v =
      (fderiv ℂ (fun b => π (b,q.2)) q.1 v.1 +
        fderiv ℝ (fun y => π (q.1,y)) q.2 v.2,v.1) := by
  have hb := hd.hasFDerivAt.comp (f := fun b => (b,q.2)) q.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)
  have he := hd.hasFDerivAt.comp (f := fun y => (q.1,y)) q.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
  have hl := hb.unique (hp.hasFDerivAt.restrictScalars ℝ)
  have hl' := DFunLike.congr_fun hl v.1
  have hr' := DFunLike.congr_fun he.fderiv v.2
  have h₁ : fderiv ℝ π q (v.1,0) = fderiv ℂ (fun b => π (b,q.2)) q.1 v.1 := hl'
  have h₂ : fderiv ℝ π q (0,v.2) = fderiv ℝ (fun y => π (q.1,y)) q.2 v.2 := hr'.symm
  have hfst : HasFDerivAt (@Prod.fst B E) (ContinuousLinearMap.fst ℝ B E) q := (ContinuousLinearMap.fst ℝ B E).hasFDerivAt (x := q)
  rw [(hd.hasFDerivAt.prodMk hfst).fderiv]
  change (fderiv ℝ π q v,v.1) = _
  rw [← h₁,← h₂,← map_add]
  rw [show (v.1,(0:E)) + (0,v.2) = v from Prod.ext (add_zero _) (zero_add _)]

theorem projection_linear {π : B × E → ℂ} {q : B × E} {J : E →L[ℝ] E}
    (hd : DifferentiableAt ℝ π q) (hp : DifferentiableAt ℂ (fun b => π (b,q.2)) q.1)
    (hs : ∀ w, fderiv ℝ (fun y => π (q.1,y)) q.2 (J w) =
      Complex.I * fderiv ℝ (fun y => π (q.1,y)) q.2 w) (v : B × E) :
    fderiv ℝ (fun r => (π r,r.1)) q (Complex.I • v.1,J v.2) =
      Complex.I • fderiv ℝ (fun r => (π r,r.1)) q v := by
  rw [projection_derivative hd hp,projection_derivative hd hp]
  exact Prod.ext (by simp [hs, mul_add]) rfl

theorem projection_surjective {π : B × E → ℂ} {q : B × E}
    (hd : DifferentiableAt ℝ π q) (hp : DifferentiableAt ℂ (fun b => π (b,q.2)) q.1)
    (hs : Function.Surjective (fderiv ℝ (fun y => π (q.1,y)) q.2)) :
    Function.Surjective (fderiv ℝ (fun r => (π r,r.1)) q) := by
  rintro ⟨z,b⟩
  obtain ⟨w,hw⟩ := hs (z - fderiv ℂ (fun r => π (r,q.2)) q.1 b)
  refine ⟨(b,w),?_⟩
  rw [projection_derivative hd hp]
  simp [hw]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block
end
