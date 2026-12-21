import Mathlib.Analysis.Complex.Liouville

/-! # Cauchy's first derivative estimate on complex normed spaces -/

namespace NonlinearHodge.PaperGeometry.MultiComplexRegularity

open Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Restriction to the complex line through a tangent vector gives the
Cauchy estimate for the operator norm of the Fréchet derivative. -/
theorem norm_fderiv_le_of_sphere {g : E → F} {p : E} {d M : ℝ}
    (hd : 0 < d) (hM : 0 ≤ M)
    (hg : ∀ q ∈ closedBall p d, DifferentiableAt ℂ g q)
    (hb : ∀ q ∈ sphere p d, ‖g q‖ ≤ M) : ‖fderiv ℂ g p‖ ≤ M / d := by
  apply ContinuousLinearMap.opNorm_le_bound' _ (div_nonneg hM hd.le)
  intro v hv
  have hnorm : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
  let r := d / ‖v‖
  have hr : 0 < r := div_pos hd hnorm
  let line : ℂ → E := fun z => p + z • v
  have hline (z : ℂ) : HasDerivAt line v z := by
    simpa [line] using (((hasDerivAt_id z).smul_const v).const_add p)
  have hdist (z : ℂ) : dist (line z) p = ‖z‖ * ‖v‖ := by
    simp [line, dist_eq_norm, norm_smul]
  have hmap : Set.MapsTo line (closedBall 0 r) (closedBall p d) := by
    intro z hz
    rw [mem_closedBall, hdist]
    exact (le_div_iff₀ hnorm).mp (mem_closedBall_zero_iff.mp hz)
  have hdiff : DifferentiableOn ℂ (g ∘ line) (closedBall 0 r) :=
    fun z hz => ((hg _ (hmap hz)).comp z (hline z).differentiableAt).differentiableWithinAt
  have hcl : DiffContOnCl ℂ (g ∘ line) (ball 0 r) := by
    apply DifferentiableOn.diffContOnCl
    simpa only [closure_ball _ hr.ne'] using hdiff
  have estimate := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hcl (fun z hz => by
    apply hb
    rw [mem_sphere, hdist, mem_sphere_zero_iff_norm.mp hz]
    exact div_mul_cancel₀ d hnorm.ne')
  have h0 : line 0 = p := by simp [line]
  have hcomp : deriv (g ∘ line) 0 = (fderiv ℂ g p) v := by
    have hh := (hg _ (hmap (mem_closedBall_self hr.le))).hasFDerivAt.comp_hasDerivAt 0 (hline 0)
    simpa only [h0] using hh.deriv
  rw [hcomp] at estimate
  calc ‖(fderiv ℂ g p) v‖ ≤ M / (d / ‖v‖) := estimate
       _ = M / d * ‖v‖ := by rw [div_div_eq_mul_div]; ring

end NonlinearHodge.PaperGeometry.MultiComplexRegularity
