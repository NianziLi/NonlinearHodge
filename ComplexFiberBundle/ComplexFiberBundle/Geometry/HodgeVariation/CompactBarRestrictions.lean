import ComplexFiberBundle.Geometry.HodgeVariation.CompactCauchyCorrection
import ComplexFiberBundle.Geometry.HodgeVariation.ProjectDiskPatching
import ComplexFiberBundle.Geometry.Energy.HiggsTangentQuadraticDifferential

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open LocalDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel

set_option maxHeartbeats 2400000

private theorem bar_smooth {f : ℂ → ℂ} {w : ℂ} (hf : ContDiffAt ℝ ∞ f w) :
    ContDiffAt ℝ 1 (fun x => dbar f x 1) w := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ f) w := hf.fderiv_right (by simp)
  simp only [dbar,antiPart_apply,smul_eq_mul,mul_one]
  exact contDiffAt_const.mul ((h.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (h.clm_apply contDiffAt_const)))

private theorem bar_affine {f : ℂ → ℂ} {z w d : ℂ} {R : ℝ}
    (hd : ScalarBar f (z + R • w) d) :
    dbar (fun x => f (z + R • x)) w 1 = R • d := by
  obtain ⟨D,hD,h⟩ := hd
  have h₁ : HasFDerivAt (fun x : ℂ => z + R • x)
      (R • ContinuousLinearMap.id ℝ ℂ) w :=
    ((hasFDerivAt_id (𝕜 := ℝ) w).const_smul R).const_add z
  have h₂ := hD.comp w h₁
  change dbar (f ∘ fun x : ℂ => z + R • x) w 1 = _
  unfold dbar
  rw [h₂.fderiv,antiPart_apply]
  change (2:ℂ)⁻¹ * (D (R • (1:ℂ)) + Complex.I * D (R • (Complex.I * 1))) = R • d
  rw [mul_one,map_smul,map_smul,h,Complex.real_smul,Complex.real_smul,Complex.real_smul]
  linear_combination (↑R * (D 1 - 2 * d) / 2) * Complex.I_mul_I

/-- The Cauchy correction of a smooth function belongs to the disk
algebra after subtraction. -/
private theorem disk_split (f : ℂ → ℂ) (hf : ∀ x ∈ Disk, ContDiffAt ℝ ∞ f x)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hA : ∀ x ∈ Disk, ‖f x‖ ≤ A) (hB : ∀ x ∈ Disk, ‖dbar f x 1‖ ≤ B) :
    ∃ (g : DiskAlgebra) (q : C(↥Disk,ℂ)),
      ‖g‖ ≤ A + ‖solver‖ * B ∧ ‖q‖ ≤ B ∧ ∀ x : ↥Disk, g.val x + solver q x = f x.val := by
  let F : C(↥Disk,ℂ) := ⟨fun x => f x.val,continuousOn_iff_continuous_domRestrict.mp
    (show ContinuousOn f Disk from fun x hx => (hf x hx).continuousAt.continuousWithinAt)⟩
  let q : C(↥Disk,ℂ) := ⟨fun x => dbar f x.val 1,continuousOn_iff_continuous_domRestrict.mp
    (show ContinuousOn (fun t => dbar f t 1) Disk from
      fun x hx => (bar_smooth (hf x hx)).continuousAt.continuousWithinAt)⟩
  have hq : ‖q‖ ≤ B := (q.norm_le hb).mpr fun x => hB _ x.property
  have hF : ‖F‖ ≤ A := (F.norm_le ha).mpr fun x => hA _ x.property
  have hh : F - solver q ∈ diskSpace := by
    apply holomorphic_on_disk
    intro z hz
    have he (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) : extend q w = dbar f w 1 :=
      extend_coe q ⟨w,ball_subset_closedBall hw⟩
    have hs : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 (extend q) w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      apply (bar_smooth (hf _ (ball_subset_closedBall hw))).congr_of_eventuallyEq
      exact (isOpen_ball.eventually_mem hw).mono he
    have hd := corrected ((hf _ (ball_subset_closedBall hz)).differentiableAt (by simp))
      hs (he z hz).symm
    apply DifferentiableAt.differentiableWithinAt
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact extend_coe (F - solver q) ⟨w,ball_subset_closedBall hw⟩
  refine ⟨⟨_,hh⟩,q,?_,hq,?_⟩
  · exact (norm_sub_le F (solver q)).trans (add_le_add hF
      ((solver.le_opNorm q).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))))
  · intro x
    exact sub_add_cancel (F x) (solver q x)

private theorem compact_split {K : Type} [TopologicalSpace K] [CompactSpace K]
    (w : C(K,↥Disk)) (hw : ∀ t, ‖(w t).val‖ < 1)
    (A B : ℝ) (U : Set C(K,ℂ))
    (h : ∀ u ∈ U, ∃ (g : DiskAlgebra) (q : C(↥Disk,ℂ)),
      ‖g‖ ≤ A ∧ ‖q‖ ≤ B ∧ ∀ t, g.val (w t) + solver q (w t) = u t) :
    IsCompact (closure U) := by
  let L := ContinuousMap.compCLM ℂ ℂ w
  let M := L.comp diskSpace.subtypeL
  let N := L.comp solver
  let a : C(K,ℂ) := ⟨fun t => (w t).val, w.continuous.subtype_val⟩
  have hm : IsCompactOperator M :=
    compact_eval a hw M (fun g t => (eval_mem (w t).property g).symm)
  have hn : IsCompactOperator N := compact_solver.clm_comp L
  apply ((hm.isCompact_closure_image_closedBall A).add
    (hn.isCompact_closure_image_closedBall B)).closure_of_subset
  intro u hu
  obtain ⟨g,q,hg,hq,he⟩ := h u hu
  exact ⟨M g,subset_closure (mem_image_of_mem M (mem_closedBall_zero_iff.mpr hg)),
    N q,subset_closure (mem_image_of_mem N (mem_closedBall_zero_iff.mpr hq)),
    ContinuousMap.ext he⟩

/-- Uniform bounds on the function and its antiholomorphic derivative
give precompactness on every smaller closed disk. -/
theorem compact_restrictions {z : ℂ} {r R C : ℝ} (hr : 0 < r) (hrR : r < R)
    (U : Set C(↥(closedBall z r),ℂ))
    (h : ∀ u ∈ U, ∃ f : ℂ → ℂ, (∀ t, f t.val = u t) ∧
      ∀ w ∈ closedBall z R, ContDiffAt ℝ ∞ f w ∧ ‖f w‖ ≤ C ∧
        ∃ d : ℂ, ScalarBar f w d ∧ ‖d‖ ≤ C) : IsCompact (closure U) := by
  have hR := hr.trans hrR
  let a := fun t : ↥(closedBall z r) => R⁻¹ • (t.val - z)
  have ha (t : ↥(closedBall z r)) : ‖a t‖ < 1 := by
    rw [show a t = R⁻¹ • (t.val - z) from rfl,norm_smul,Real.norm_of_nonneg
      (inv_pos.mpr hR).le,← dist_eq_norm,inv_mul_lt_iff₀ hR,mul_one]
    exact (mem_closedBall.mp t.property).trans_lt hrR
  let w : C(↥(closedBall z r),↥Disk) :=
    ⟨fun t => ⟨a t,mem_closedBall_zero_iff.mpr (ha t).le⟩,by unfold a; fun_prop⟩
  apply compact_split w ha (|C| + ‖solver‖ * (R * |C|)) (R * |C|) U
  intro u hu
  obtain ⟨f,hf,h₁⟩ := h u hu
  let F := fun x : ℂ => f (z + R • x)
  have hm (x : ℂ) (hx : x ∈ Disk) : z + R • x ∈ closedBall z R := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le (mem_closedBall_zero_iff.mp hx)
  have hA : ContDiff ℝ ∞ (fun x : ℂ => z + R • x) := by fun_prop
  have hs (x : ℂ) (hx : x ∈ Disk) : ContDiffAt ℝ ∞ F x :=
    (h₁ _ (hm x hx)).1.comp x hA.contDiffAt
  have hd (x : ℂ) (hx : x ∈ Disk) : ‖dbar F x 1‖ ≤ R * |C| := by
    obtain ⟨d,hd,hd'⟩ := (h₁ _ (hm x hx)).2.2
    unfold F
    rw [bar_affine hd,norm_smul,Real.norm_of_nonneg hR.le]
    exact mul_le_mul_of_nonneg_left (hd'.trans (le_abs_self _)) hR.le
  obtain ⟨g,q,hg,hq,he⟩ := disk_split F hs (abs_nonneg C)
    (mul_nonneg hR.le (abs_nonneg C)) (fun x hx => (h₁ _ (hm x hx)).2.1.trans (le_abs_self C)) hd
  refine ⟨g,q,hg,hq,fun t => (he (w t)).trans ?_⟩
  change f (z + R • (R⁻¹ • (t.val - z))) = u t
  rw [smul_inv_smul₀ hR.ne',add_sub_cancel,hf]

/-- The same interior compactness with a bound on the holomorphic
derivative, expressed using conjugation. -/
theorem compact_restrictions_conj {z : ℂ} {r R C : ℝ} (hr : 0 < r) (hrR : r < R)
    (U : Set C(↥(closedBall z r),ℂ))
    (h : ∀ u ∈ U, ∃ f : ℂ → ℂ, (∀ t, f t.val = u t) ∧
      ∀ w ∈ closedBall z R, ContDiffAt ℝ ∞ f w ∧ ‖f w‖ ≤ C ∧
        ∃ d : ℂ, ScalarBar (fun x => star (f x)) w d ∧ ‖d‖ ≤ C) :
    IsCompact (closure U) := by
  have hh : IsCompact (closure (star '' U)) := by
    apply compact_restrictions (C := C) hr hrR
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨f,hf,h₁⟩ := h u hu
    refine ⟨fun x => star (f x),fun t => congrArg star (hf t),?_⟩
    intro w hw
    obtain ⟨hs,hb,hd⟩ := h₁ w hw
    exact ⟨Complex.conjCLE.contDiff.contDiffAt.comp w hs,(norm_star _).le.trans hb,hd⟩
  apply (hh.image continuous_star).closure_of_subset
  intro u hu
  exact ⟨star u,subset_closure (mem_image_of_mem _ hu),star_star u⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
