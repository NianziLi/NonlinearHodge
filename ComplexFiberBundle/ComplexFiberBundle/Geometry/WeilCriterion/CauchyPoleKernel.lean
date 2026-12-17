import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import ComplexFiberBundle.Geometry.WeilCriterion.LocalCauchyCorrection

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff
open NonlinearHodge.PaperGeometry.LocalDolbeault NonlinearHodge.PaperGeometry.CauchyTransform

namespace ComplexFiberBundle.Cohomology.SerreDuality

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : ℂ → E} {χ : ℂ → ℂ} {w z : ℂ}

def pole (χ : ℂ → ℂ) (w z : ℂ) := -(dbar χ z 1) * cauchyKernel (z-w)


theorem correction_integral (χ : ℂ → ℂ) (a : ℂ → E) (z : ℂ) :
    correction χ a z = ∫ w, pole χ w z • a w := by
  rw [correction,solve,← integral_smul]
  simp only [pole,mul_smul]

theorem pole_zero (h : ∀ᶠ v in 𝓝 w, χ v = 1) :
    pole χ w =ᶠ[𝓝 w] 0 := by
  have he : χ =ᶠ[𝓝 w] fun _ => (1 : ℂ) := h
  filter_upwards [he.eventuallyEq_nhds] with z hz
  rw [pole,dbar_congr_germ hz,dbar_eq_zero_of_differentiableAt (differentiableAt_const _)]
  simp

theorem pole_tsupport (χ : ℂ → ℂ) (w : ℂ) : tsupport (pole χ w) ⊆ tsupport χ := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro z hz
  by_contra h
  apply hz
  rw [pole,dbar_congr_germ (notMem_tsupport_iff_eventuallyEq.mp h),
    show (0 : ℂ → ℂ) = fun _ => (0:ℂ) from rfl,
    dbar_eq_zero_of_differentiableAt (differentiableAt_const (0:ℂ))]
  simp

theorem pole_compact (hc : HasCompactSupport χ) (w : ℂ) :
    HasCompactSupport (pole χ w) :=
  IsCompact.of_isClosed_subset hc (isClosed_tsupport _) (pole_tsupport _ _)

private theorem pi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero

theorem pole_smooth (hχ : ContDiff ℝ ∞ χ) (h : ∀ᶠ v in 𝓝 w, χ v = 1) :
    ContDiff ℝ ∞ (pole χ w) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z = w
  · subst z
    exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq (pole_zero h)
  have hf := (contDiff_infty_iff_fderiv.mp hχ).2
  have hd : ContDiff ℝ ∞ (fun y => dbar χ y 1) := by
    simp only [dbar,antiPart_apply]
    exact (contDiff_const (c := (2:ℂ)⁻¹)).smul ((hf.clm_apply (contDiff_const (c := (1:ℂ)))).add
      ((contDiff_const (c := Complex.I)).smul
        (hf.clm_apply (contDiff_const (c := Complex.I • (1:ℂ))))))
  have hg : ContDiffAt ℝ ∞ (fun y : ℂ => (Real.pi:ℂ)*(y-w)) z := by fun_prop
  exact hd.contDiffAt.neg.mul (hg.inv (mul_ne_zero pi_ne (sub_ne_zero.mpr hz)))

theorem pole_dbar (hχ : ContDiff ℝ ∞ χ) (hz : z ≠ w) :
    dbar (fun y => -χ y * cauchyKernel (y-w)) z 1 = pole χ w z := by
  let f := fun y => cauchyKernel (y-w)
  have hf : DifferentiableAt ℂ f z := by
    have h : DifferentiableAt ℂ (fun y : ℂ => (Real.pi:ℂ)*(y-w)) z := by fun_prop
    exact h.inv (mul_ne_zero pi_ne (sub_ne_zero.mpr hz))
  let L := ContinuousLinearMap.mul ℂ ℂ
  have hd := dbar_frame (L.differentiableAt.comp z hf.neg)
    (hχ.differentiable (by simp) z) 1
  have eq : (fun y => -χ y * cauchyKernel (y-w)) = fun y => (L ∘ (-f)) y (χ y) := by
    ext y
    change -χ y * f y = -f y * χ y
    ring
  rw [eq]
  exact hd.trans (show -f z * dbar χ z 1 = -(dbar χ z 1) * f z by ring)

open scoped Classical in
def poleMap (χ : ℂ → ℂ) (K : Set ℂ) (w : ℂ) : C(↥K,ℂ) :=
  if h : Continuous (pole χ w) then ⟨fun z => pole χ w z.val,h.comp continuous_subtype_val⟩
  else 0

theorem poleMap_apply (K : Set ℂ) (hχ : ContDiff ℝ ∞ χ)
    (h : ∀ᶠ v in 𝓝 w, χ v = 1) (z : ↥K) : poleMap χ K w z = pole χ w z.val := by
  rw [poleMap,dite_eq_left (pole_smooth hχ h).continuous]
  rfl

private theorem local_inv (w : ℂ) {R : ℝ} (hr : 0 < R) :
    ∃ g : ℂ → ℂ, Continuous g ∧ ∀ z, R ≤ dist z w → g z = (z-w)⁻¹ := by
  let β : ContDiffBump w := ⟨R/2,R,by positivity,by linarith⟩
  let g := fun z => (1 - (β z:ℂ)) * (z-w)⁻¹
  refine ⟨g,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro z
    by_cases hz : z = w
    · subst z
      apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [closedBall_mem_nhds w β.rIn_pos] with y hy
      simp [g,β.one_of_mem_closedBall hy]
    exact (continuousAt_const.sub (Complex.continuous_ofReal.comp β.continuous).continuousAt).mul
      ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hz))
  · intro z hz
    simp [g,β.zero_of_le_dist hz]

set_option maxHeartbeats 2400000

/-- The transform kernel depends holomorphically on the position w
as a continuous function of the other variable on every compact set. -/
theorem poleMap_holomorphic (K : Set ℂ) [CompactSpace ↥K] (hχ : ContDiff ℝ ∞ χ)
    (h : ∀ᶠ v in 𝓝 w, χ v = 1) : DifferentiableAt ℂ (poleMap χ K) w := by
  have he : χ =ᶠ[𝓝 w] fun _ => (1 : ℂ) := h
  obtain ⟨R,hr,hb⟩ := Metric.mem_nhds_iff.mp he.eventuallyEq_nhds
  obtain ⟨g,hg,hg'⟩ := local_inv w hr
  let B : C(↥K,ℂ) := ⟨fun z => g z.val,hg.comp continuous_subtype_val⟩
  let S := fun v : ℂ => (v-w) • B
  let D := fun v : ℂ => 1 - S v
  have hs : DifferentiableAt ℂ S w := by unfold S; fun_prop
  have hd : DifferentiableAt ℂ D w := by unfold D S; fun_prop
  have hu : IsUnit (D w) := by simp [D,S]
  have hi := (differentiableAt_inverse (𝕜 := ℂ) hu).comp w hd
  have ht := (differentiableAt_const (poleMap χ K w)).mul hi
  apply ht.congr_of_eventuallyEq
  have hl : ∀ᶠ v in 𝓝 w, ‖S v‖ < 1 :=
    hs.continuousAt.norm.eventually (gt_mem_nhds (by simp [S]))
  filter_upwards [hl,ball_mem_nhds w hr] with v hv hv'
  have hv₀ : IsUnit (D v) := ⟨Units.oneSub (S v) hv,rfl⟩
  have hv₁ : ∀ᶠ t in 𝓝 v, χ t = 1 := hb hv'
  have eq : poleMap χ K v * D v = poleMap χ K w := by
    ext z
    rw [ContinuousMap.mul_apply,poleMap_apply _ hχ hv₁,poleMap_apply _ hχ h]
    change pole χ v z.val * (1 - (v-w)*g z.val) = pole χ w z.val
    by_cases hz : z.val ∈ ball w R
    · have e : χ =ᶠ[𝓝 z.val] fun _ => (1:ℂ) := hb hz
      simp [pole,dbar_congr_germ e,
        dbar_eq_zero_of_differentiableAt (differentiableAt_const (1:ℂ))]
    have hz₀ : z.val ≠ w := fun e => hz (e.symm ▸ mem_ball_self hr)
    have hz₁ : z.val ≠ v := fun e => hz (e.symm ▸ hv')
    rw [hg' _ (not_lt.mp hz),pole,pole,cauchyKernel,cauchyKernel]
    have h₁ := sub_ne_zero.mpr hz₀
    have h₂ := sub_ne_zero.mpr hz₁
    have hp := pi_ne
    field_simp
    ring
  change poleMap χ K v = poleMap χ K w * Ring.inverse (D v)
  rw [←eq,mul_assoc,Ring.mul_inverse_cancel _ hv₀,mul_one]

theorem cauchyPoleKernel (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (h : ∀ᶠ v in 𝓝 w, χ v = 1) :
    ContDiff ℝ ∞ (pole χ w) ∧ HasCompactSupport (pole χ w) ∧
    tsupport (pole χ w) ⊆ tsupport χ ∧ w ∉ tsupport (pole χ w) ∧
    (∀ z ≠ w, dbar (fun y => -χ y * cauchyKernel (y-w)) z 1 = pole χ w z) ∧
    (∀ (K : Set ℂ) [CompactSpace ↥K],
      (∀ z : ↥K, poleMap χ K w z = pole χ w z.val) ∧
      DifferentiableAt ℂ (poleMap χ K) w) ∧
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (a : ℂ → F) (z : ℂ),
      correction χ a z = ∫ v, pole χ v z • a v :=
  ⟨pole_smooth hχ h,pole_compact hc _,pole_tsupport χ _,
    notMem_tsupport_iff_eventuallyEq.mpr (pole_zero h),fun _ hz => pole_dbar hχ hz,
    fun K _ => ⟨poleMap_apply K hχ h,poleMap_holomorphic K hχ h⟩,
    fun _ _ _ => correction_integral χ⟩

end ComplexFiberBundle.Cohomology.SerreDuality
