import ComplexFiberBundle.Geometry.GaugeTheory.HitchinFlatSquare

/-! # A flat connection pulled back along a smooth square -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {A E : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hasDerivAt_continuousMap_of_pointwise
    (f h : ℝ → C(Time,A)) (hContinuous : Continuous h)
    (pointwise : ∀ s t, HasDerivAt (fun r => f r t) (h s t) s) (s : ℝ) :
    HasDerivAt f (h s) s := by
  have integral (r : ℝ) : (∫ x in (0 : ℝ)..r, h x) = f r - f 0 := by
    ext t
    let ev : C(Time,A) →L[ℝ] A := ContinuousMap.evalCLM ℝ t
    change ev (∫ x in (0 : ℝ)..r, h x) = f r t - f 0 t
    rw [← ev.intervalIntegral_comp_comm (hContinuous.intervalIntegrable 0 r)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => pointwise x t)
      ((ev.continuous.comp hContinuous).intervalIntegrable 0 r)
  have d := intervalIntegral.integral_hasDerivAt_right
    (hContinuous.intervalIntegrable 0 s)
    hContinuous.aestronglyMeasurable.stronglyMeasurableAtFilter hContinuous.continuousAt
  rw [show (fun r => ∫ x in (0 : ℝ)..r, h x) = fun r => f r - f 0 from funext integral] at d
  simpa only [sub_add_cancel] using d.add_const (f 0)

/-- Matrix curvature of the connection d+A in constant coordinate directions. -/
def matrixCurvature (connection : E → E →L[ℝ] A) (x u v : E) : A :=
  fderiv ℝ connection x u v - fderiv ℝ connection x v u + connection x u * connection x v - connection x v * connection x u

local notation "e₁" => ((1, 0) : ℝ × ℝ)
local notation "e₂" => ((0, 1) : ℝ × ℝ)

/-- In the chosen coordinate direction, the pulled-back coefficient for the ODE. -/
def pullCoefficient (connection : E → E →L[ℝ] A) (H : ℝ × ℝ → E)
    (v : ℝ × ℝ) (p : ℝ × ℝ) : A :=
  -connection (H p) (fderiv ℝ H p v)

omit [CompleteSpace A] in
theorem continuous_pullCoefficient {connection : E → E →L[ℝ] A} {H : ℝ × ℝ → E}
    (hConnection : Continuous connection) (hH : ContDiff ℝ 2 H) (v : ℝ × ℝ) :
    Continuous (pullCoefficient connection H v) :=
  ((hConnection.comp hH.continuous).clm_apply ((hH.continuous_fderiv (by norm_num)).clm_apply
    continuous_const)).neg

private def pullPartial (connection : E → E →L[ℝ] A) (H : ℝ × ℝ → E)
    (v w : ℝ × ℝ) (p : ℝ × ℝ) : A :=
  -(fderiv ℝ connection (H p) (fderiv ℝ H p w) (fderiv ℝ H p v) +
    connection (H p) (fderiv ℝ (fderiv ℝ H) p w v))

omit [CompleteSpace A] in
private theorem continuous_pullPartial {connection : E → E →L[ℝ] A} {H : ℝ × ℝ → E}
    (hConnection : ContDiff ℝ 1 connection) (hH : ContDiff ℝ 2 H) (v w : ℝ × ℝ) :
    Continuous (pullPartial connection H v w) := by
  have dH := hH.continuous_fderiv (by norm_num)
  have ddH := (hH.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  exact (((((hConnection.continuous_fderiv one_ne_zero).comp hH.continuous).clm_apply
    (dH.clm_apply continuous_const)).clm_apply (dH.clm_apply continuous_const)).add
    ((hConnection.continuous.comp hH.continuous).clm_apply
      ((ddH.clm_apply continuous_const).clm_apply continuous_const))).neg

omit [CompleteSpace A] in
private theorem hasDerivAt_pullCoefficient {connection : E → E →L[ℝ] A} {H : ℝ × ℝ → E}
    (hConnection : ContDiff ℝ 1 connection) (hH : ContDiff ℝ 2 H) (v : ℝ × ℝ)
    {p : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {s : ℝ} (dp : HasDerivAt p w s) :
    HasDerivAt (pullCoefficient connection H v ∘ p) (pullPartial connection H v w (p s)) s := by
  have dH := ((hH.differentiable (by norm_num)) (p s)).hasFDerivAt.comp_hasDerivAt s dp
  have dConnection := ((hConnection.differentiable one_ne_zero) (H (p s))).hasFDerivAt.comp_hasDerivAt s dH
  have ddH := (((hH.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero)
    (p s)).hasFDerivAt.comp_hasDerivAt s dp
  exact (dConnection.clm_apply (ddH.clm_apply (hasDerivAt_const s v))).neg.congr_deriv (by
    dsimp only [Function.comp_def, pullPartial]
    rw [map_zero, add_zero])

omit [CompleteSpace A] in
private theorem pullPartial_flat {connection : E → E →L[ℝ] A} {H : ℝ × ℝ → E}
    (hH : ContDiff ℝ 2 H) (p : ℝ × ℝ)
    (flat : matrixCurvature connection (H p) (fderiv ℝ H p e₁) (fderiv ℝ H p e₂) = 0) :
    pullPartial connection H e₁ e₂ p = pullPartial connection H e₂ e₁ p +
      pullCoefficient connection H e₂ p * pullCoefficient connection H e₁ p -
      pullCoefficient connection H e₁ p * pullCoefficient connection H e₂ p := by
  have symm := (hH.contDiffAt (x := p)).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]) e₂ e₁
  unfold pullPartial pullCoefficient
  rw [symm]
  unfold matrixCurvature at flat
  simp only [neg_mul, mul_neg, neg_neg]
  exact eq_of_sub_eq_zero (by rw [← flat]; abel)

/-- A continuous coefficient on a square restricted to a horizontal side. -/
def coefficientSlice (k : ℝ × ℝ → A) (hk : Continuous k) (s : ℝ) : C(Time,A) :=
  ⟨fun t => k (s,t.val), hk.comp (continuous_const.prodMk continuous_subtype_val)⟩

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem continuous_coefficientSlice (k : ℝ × ℝ → A) (hk : Continuous k) :
    Continuous (coefficientSlice k hk) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (hk.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

/-- For a C¹ matrix connection and a C² coordinate square, vanishing curvature
on the interior implies equality of transport along the two boundary routes. -/
theorem transport_boundary_of_matrixCurvature_zero
    (connection : E → E →L[ℝ] A) (hConnection : ContDiff ℝ 1 connection)
    (H : ℝ × ℝ → E) (hH : ContDiff ℝ 2 H)
    (flat : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      matrixCurvature connection (H (s,t)) (fderiv ℝ H (s,t) e₁) (fderiv ℝ H (s,t) e₂) = 0) :
    let horizontal (s : ℝ) : C(Time,A) := coefficientSlice (pullCoefficient connection H e₂)
      (continuous_pullCoefficient hConnection.continuous hH e₂) s
    let vertical (t : ℝ) : C(Time,A) :=
      ⟨fun s => pullCoefficient connection H e₁ (s.val,t),
        (continuous_pullCoefficient hConnection.continuous hH e₁).comp
          (continuous_subtype_val.prodMk continuous_const)⟩
    solution (horizontal 1) endTime * solution (vertical 0) endTime =
      solution (vertical 1) endTime * solution (horizontal 0) endTime := by
  let a := coefficientSlice (pullCoefficient connection H e₂) (continuous_pullCoefficient hConnection.continuous hH e₂)
  let b := coefficientSlice (pullCoefficient connection H e₁) (continuous_pullCoefficient hConnection.continuous hH e₁)
  let h := coefficientSlice (pullPartial connection H e₂ e₁) (continuous_pullPartial hConnection hH e₂ e₁)
  have horizontal (s : ℝ) : HasDerivAt a (h s) s := by
    apply hasDerivAt_continuousMap_of_pointwise a h (continuous_coefficientSlice _ _) _ s
    intro r t
    exact hasDerivAt_pullCoefficient hConnection hH e₂ ((hasDerivAt_id r).prodMk (hasDerivAt_const r t.val))
  have vertical (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (extend (b s)) (extend (h s) t + extend (a s) t * extend (b s) t -
        extend (b s) t * extend (a s) t) t := by
    have d := hasDerivAt_pullCoefficient hConnection hH e₁ ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    have near : extend (b s) =ᶠ[𝓝 t] fun r => pullCoefficient connection H e₁ (s,r) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      exact extend_coe (b s) ⟨r,Ioo_subset_Icc_self hr⟩
    refine (d.congr_of_eventuallyEq near).congr_deriv ?_
    let t' : Time := ⟨t,Ioo_subset_Icc_self ht⟩
    change _ = extend (h s) t'.val + extend (a s) t'.val * extend (b s) t'.val -
      extend (b s) t'.val * extend (a s) t'.val
    simp only [extend_coe]
    exact pullPartial_flat hH (s,t) (flat s hs t ht)
  exact transport_boundary_of_flat_square a b h (continuous_coefficientSlice _ _).continuousOn
    (continuous_coefficientSlice _ _).continuousOn (fun s _ => horizontal s) vertical

end NonlinearHodge.PaperGeometry.RelativeHolonomy
