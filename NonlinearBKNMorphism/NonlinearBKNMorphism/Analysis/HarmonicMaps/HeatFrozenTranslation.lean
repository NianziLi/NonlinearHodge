import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatGaussianParametrix
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrozenPotential
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 250000

section Bounds

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : X} {M N : ℝ} {f : X → Y}

/-- A common bound at a point for a function and its derivative. -/
structure FirstBound (f : X → Y) (x : X) (M : ℝ) : Prop where
  diff : DifferentiableAt ℝ f x
  val : ‖f x‖ ≤ M
  der : ‖fderiv ℝ f x‖ ≤ M

theorem FirstBound.nonneg (h : FirstBound f x M) : 0 ≤ M := (norm_nonneg _).trans h.val

theorem FirstBound.post (h : FirstBound f x M) (L : Y →L[ℝ] Z) (hL : ‖L‖ ≤ 1) :
    FirstBound (fun y => L (f y)) x M := by
  refine ⟨L.differentiableAt.comp x h.diff,?_,?_⟩
  · exact (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans h.val)
  · change ‖fderiv ℝ (L ∘ f) x‖ ≤ M
    rw [(L.hasFDerivAt.comp x h.diff.hasFDerivAt).fderiv]
    exact (L.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans h.der)

theorem FirstBound.apply {g : X → Y →L[ℝ] Z} (a : FirstBound g x M) (b : FirstBound f x N) :
    FirstBound (fun y => (g y) (f y)) x (2*(M*N)) := by
  have hM := a.nonneg
  have hN := b.nonneg
  refine ⟨a.diff.clm_apply b.diff,?_,?_⟩
  · have h := ((g x).le_opNorm _).trans (mul_le_mul a.val b.val (norm_nonneg _) hM)
    exact h.trans (by rw [two_mul]; exact le_add_of_nonneg_right (by positivity))
  · rw [fderiv_clm_apply a.diff b.diff,two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((g x).opNorm_comp_le _).trans (mul_le_mul a.val b.der (norm_nonneg _) hM)
    · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM hN) fun u => ?_
      change ‖fderiv ℝ g x u (f x)‖ ≤ _
      have hu := ((fderiv ℝ g x).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right a.der (norm_nonneg _))
      refine ((fderiv ℝ g x u).le_opNorm _).trans ?_
      exact (mul_le_mul hu b.val (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem FirstBound.smul {g : X → ℝ} (a : FirstBound g x M) (b : FirstBound f x N) :
    FirstBound (fun y => g y • f y) x (2 * (M*N)) := by
  have hM := a.nonneg
  have hN := b.nonneg
  refine ⟨a.diff.smul b.diff,?_,?_⟩
  · rw [norm_smul,two_mul]
    exact (mul_le_mul a.val b.val (norm_nonneg _) hM).trans (le_add_of_nonneg_right (by positivity))
  · change ‖fderiv ℝ (g • f) x‖ ≤ _
    rw [fderiv_smul a.diff b.diff,two_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply]
    exact add_le_add (mul_le_mul a.val b.der (norm_nonneg _) hM)
      (mul_le_mul a.der b.val (norm_nonneg _) hM)


theorem FirstBound.compose {g : X → Y →L[ℝ] Z} {u : X → X →L[ℝ] Y}
    (a : FirstBound g x M) (b : FirstBound u x N) :
    FirstBound (fun y => (g y).comp (u y)) x (2*(M*N)) := by
  have hM := a.nonneg
  have hN := b.nonneg
  have h := a.diff.hasFDerivAt.clm_comp b.diff.hasFDerivAt
  refine ⟨h.differentiableAt,?_,?_⟩
  · have h₀ := ((g x).opNorm_comp_le _).trans (mul_le_mul a.val b.val (norm_nonneg _) hM)
    exact h₀.trans (by rw [two_mul]; exact le_add_of_nonneg_right (by positivity))
  · rw [h.fderiv,two_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    change ‖(g x).comp (fderiv ℝ u x w) + (fderiv ℝ g x w).comp (u x)‖ ≤ _
    rw [add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have hw := ((fderiv ℝ u x).le_opNorm w).trans (mul_le_mul_of_nonneg_right b.der (norm_nonneg _))
      exact ((g x).opNorm_comp_le _).trans ((mul_le_mul a.val hw (norm_nonneg _) hM).trans_eq (by ring))
    · have hw := ((fderiv ℝ g x).le_opNorm w).trans (mul_le_mul_of_nonneg_right a.der (norm_nonneg _))
      exact ((fderiv ℝ g x w).opNorm_comp_le _).trans
        ((mul_le_mul hw b.val (norm_nonneg _) (by positivity)).trans_eq (by ring))

theorem FirstBound.smulRight {g : X → X →L[ℝ] ℝ}
    (a : FirstBound g x M) (b : FirstBound f x N) :
    FirstBound (fun y => (g y).smulRight (f y)) x (2*(M*N)) := by
  let B : (X →L[ℝ] ℝ) →L[ℝ] Y →L[ℝ] X →L[ℝ] Y := ContinuousLinearMap.smulRightL ℝ X Y
  have hn : ‖B‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
    exact (ContinuousLinearMap.norm_smulRight_apply u w).le
  have h := a.post B hn
  exact h.apply b

theorem FirstBound.const (x : X) (a : Y) : FirstBound (fun _ => a) x ‖a‖ :=
  ⟨differentiableAt_const _,le_rfl,by simp⟩

theorem FirstBound.translate (z : X) (h : FirstBound f (x-z) M) :
    FirstBound (fun y => f (y-z)) x M := by
  have hs := (hasFDerivAt_id (𝕜:=ℝ) x).sub_const z
  have hd := h.diff.hasFDerivAt.comp x hs
  refine ⟨hd.differentiableAt,h.val,?_⟩
  change ‖fderiv ℝ (f ∘ fun t => id t - z) x‖ ≤ M
  rw [hd.fderiv]
  exact h.der

end Bounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem FirstBound.gaussian {s M : ℝ} (hs : 0 < s) {v : E → E} {x : E}
    (h : FirstBound v x M) :
    FirstBound (fun y => kernel s (v y)) x ((1+M^2/(2*s))*kernel s (v x)) := by
  have hk : DifferentiableAt ℝ (kernel s) (v x) :=
    ((kernel_smooth hs (v x)).comp (v x) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by simp)
  have hp := kernel_nonneg s (v x)
  have hM := h.nonneg
  have hc := hk.hasFDerivAt.comp x h.diff.hasFDerivAt
  refine ⟨hc.differentiableAt,?_,?_⟩
  · rw [Real.norm_eq_abs,abs_of_nonneg hp,add_mul,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  · change ‖fderiv ℝ (kernel s ∘ v) x‖ ≤ _
    rw [hc.fderiv,add_mul,one_mul]
    refine le_trans ?_ (le_add_of_nonneg_left hp)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    rw [ContinuousLinearMap.comp_apply,Real.norm_eq_abs,kernel_deriv hs,
      abs_mul,abs_neg,abs_div,abs_of_pos (by positivity : 0 < 2*s),abs_of_nonneg hp]
    have hu := ((fderiv ℝ v x).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right h.der (norm_nonneg _))
    have hu' := (abs_real_inner_le_norm _ _).trans (mul_le_mul h.val hu (norm_nonneg _) hM)
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hu' (by positivity : 0 ≤ 2*s))
      hp).trans_eq (by ring)

private theorem moveBound {s L R H K : ℝ} (hs : 0 < s) (hL : 1 ≤ L) (hR : 0 ≤ R)
    (hH : 0 ≤ H) {m : ℝ} (_hm : 0 ≤ m) (hK : H ≤ m*K) :
    2 * ((2 * ((2 * (‖(-(1 / (2*s)) : ℝ)‖ *
      (2 * (L * ((1+(2*(L*R))^2/(2*s))*H))))) * (2 * ((2 * (L*R)) * L)))) * L) ≤
    (64 * L^6 * m) * ((R^3 / s^2 + R/s) * K) := by
  have hP := zero_lt_one.trans_le hL
  rw [Real.norm_eq_abs,abs_neg,abs_of_pos (by positivity : 0 < 1/(2*s))]
  calc
    _ = (64 * L^6 * (R^3/s^2) + 32 * L^4 * (R/s)) * H := by ring
    _ ≤ (64 * L^6 * (R^3/s^2) + 64 * L^6 * (R/s)) * (m*K) := by
      have he := pow_le_pow_right₀ hL (by decide : 4 ≤ 6)
      gcongr
      norm_num
    _ = _ := by ring

/-- The integrand of the spatial gradient after the substitution z = x-y. -/
def translatedGradient (A : E → E ≃L[ℝ] E) (s : ℝ) (g : E → F) (z x : E) : E →L[ℝ] F :=
  (frozenGradient A s x (x-z)).smulRight (g (x-z))

/-- Differentiating while keeping z fixed avoids the nonintegrable s⁻¹
Hessian bound. Only the coefficients and the source are differentiated. -/
theorem translatedGradient_bound (A : E → E ≃L[ℝ] E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, FirstBound (fun y => (A y).symm.toContinuousLinearMap) x L)
    (hw : ∀ x, FirstBound (weight A) x L) {s : ℝ} (hs : 0 < s)
    {g : E → F} (hg : ∀ x, FirstBound g x L) (z x : E) :
    FirstBound (translatedGradient A s g z) x
      ((64 * L^6 * L ^ Module.finrank ℝ E) * majorant L s z) := by
  let P := fun y => (A (y-z)).symm.toContinuousLinearMap
  let v := fun y => P y z
  have hP : FirstBound P x L := (hi (x-z)).translate z
  have hv : FirstBound v x (2*(L*‖z‖)) := hP.apply (FirstBound.const x z)
  have hK := hv.gaussian hs
  have hW := (hw (x-z)).translate z
  have hF := (hg (x-z)).translate z
  have hI := hv.post (innerSL ℝ) (norm_innerSL_le ℝ)
  have hT := hI.compose hP
  have hU := (FirstBound.const x (-(1 / (2*s)) : ℝ)).smul (hW.smul hK)
  have hV := hU.smul hT
  have hJ := hV.smulRight hF
  have he : translatedGradient A s g z = fun y =>
      ((((-(1 / (2*s)) : ℝ) • (weight A (y-z) • kernel s (v y))) •
          ((innerSL ℝ (v y)).comp (P y))) : E →L[ℝ] ℝ).smulRight (g (y-z)) := by
    funext y
    apply congrArg (fun l : E →L[ℝ] ℝ => l.smulRight (g (y-z)))
    apply ContinuousLinearMap.ext
    intro u
    change frozenGradient A s y (y-z) u = _
    rw [frozenGradient,frozen_fderiv A hs,sub_sub_cancel,kernel_deriv hs]
    change _ = (-(1/(2*s)) * (weight A (y-z) * kernel s ((A (y-z)).symm z))) *
      inner ℝ ((A (y-z)).symm z) ((A (y-z)).symm u)
    ring
  have hL' := zero_lt_one.trans_le hL
  have he' : ‖z‖ ≤ L*‖v x‖ := by
    have hu := (A (x-z)).toContinuousLinearMap.le_opNorm (v x)
    change ‖A (x-z) ((A (x-z)).symm z)‖ ≤ _ at hu
    rw [ContinuousLinearEquiv.apply_symm_apply] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (ha _) (norm_nonneg _))
  have hu := moveBound hs hL (norm_nonneg z) (kernel_nonneg s (v x))
    (pow_nonneg hL'.le _) (kernel_dilate hL hs (v x) z he')
  rw [he]
  exact ⟨hJ.diff,hJ.val.trans hu,hJ.der.trans hu⟩
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
