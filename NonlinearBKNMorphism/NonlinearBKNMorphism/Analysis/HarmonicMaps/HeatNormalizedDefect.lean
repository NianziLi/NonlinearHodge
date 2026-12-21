import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatGaussianAmplitude

noncomputable section
open scoped ContDiff RealInnerProductSpace
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι]

def normalizedBilinear (τ : ℝ) (v u w : E) : ℝ :=
  τ * inner ℝ v u * inner ℝ v w / 4 - τ ^ 3 * inner ℝ u w / 2

variable [FiniteDimensional ℝ E]

/-- Residual in scaled variables after factoring out a fixed Gaussian
and the inverse square root of time. The coefficient difference Δ is
normalized by the space-time scale. -/
def normalizedDefect (e : OrthonormalBasis ι ℝ E) (D : ℝ) (P : E →L[ℝ] E)
    (τ : ℝ) (q : E) (X Δ : E →L[ℝ] E) (J : ℝ) (b : E) : ℝ :=
  let v := P q
  let a := fun i => P (X (e i))
  let d := fun i => P (Δ (e i))
  let B := normalizedBilinear τ v
  J * D ^ Module.finrank ℝ E * amplitude D P τ q *
    (τ ^ 3 * inner ℝ v (P b) / 2 - ∑ i, (B (d i) (a i) + B (e i) (d i)))

private theorem scaled_hessian {s w M τ : ℝ} (hs : 0 < s) (hw : 0 < w)
    (ht : τ = Real.sqrt s / w) (r v : E) (hr : w • v = r)
    (hK : kernel s r = M * τ ^ 4) (u p : E) :
    w * fderiv ℝ (fderiv ℝ (kernel s)) r u p =
      M / Real.sqrt s * normalizedBilinear τ v u p := by
  rw [kernel_hessian hs,hK,← hr,real_inner_smul_left,real_inner_smul_left,
    normalizedBilinear,ht]
  have hr' : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  generalize hb : Real.sqrt s = b
  rw [hb] at hr'
  have he : b ^ 2 = s := hb ▸ Real.sq_sqrt hs.le
  rw [← he]
  field_simp

private theorem scaled_drift {s w M τ : ℝ} (hs : 0 < s) (hw : 0 < w)
    (ht : τ = Real.sqrt s / w) (r v : E) (hr : w • v = r)
    (hK : kernel s r = M * τ ^ 4) (u : E) :
    fderiv ℝ (kernel s) r u = -(M / Real.sqrt s * (τ ^ 3 * inner ℝ v u / 2)) := by
  rw [kernel_deriv hs,hK,← hr,real_inner_smul_left,ht]
  have hr' : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  generalize hb : Real.sqrt s = b
  rw [hb] at hr'
  have he : b ^ 2 = s := hb ▸ Real.sq_sqrt hs.le
  rw [← he]
  field_simp

/-- Exact normalized defect formula for an arbitrary moving frame and
drift. Only the phase condition and positivity of time and scale enter
the factorization. -/
theorem defect_normalized (e : OrthonormalBasis ι ℝ E) (A : E → E ≃L[ℝ] E) (b : E → E)
    (D : ℝ) (hD : 0 < D) {s : ℝ} (hs : 0 < s) (x y : E)
    (h : 0 < phase D (A y).symm.toContinuousLinearMap
      (lagScale s (x-y)) (lagVector s (x-y))) :
    defect e A b s x y =
      (kernel (D^2*s) (x-y) / Real.sqrt s) *
        normalizedDefect e D (A y).symm.toContinuousLinearMap
          (lagScale s (x-y)) (lagVector s (x-y))
          (A x).toContinuousLinearMap
          ((Real.sqrt s + ‖x-y‖)⁻¹ •
            ((A x).toContinuousLinearMap - (A y).toContinuousLinearMap)) (weight A y) (b x) := by
  let P := (A y).symm.toContinuousLinearMap
  let z := x-y
  let w := Real.sqrt s + ‖z‖
  let τ := lagScale s z
  let q := lagVector s z
  let v := P q
  let r := P z
  let X := (A x).toContinuousLinearMap
  let Δ := w⁻¹ • (X - (A y).toContinuousLinearMap)
  let a := fun i => P (X (e i))
  let d := fun i => P (Δ (e i))
  let B := normalizedBilinear τ v
  let M := kernel (D ^ 2 * s) z * D ^ Module.finrank ℝ E * amplitude D P τ q
  let H := fderiv ℝ (fderiv ℝ (kernel s)) r
  have hw : 0 < w := by unfold w; positivity
  have hr : w • v = r := by
    change w • P (w⁻¹ • z) = P z
    rw [← map_smul,smul_inv_smul₀ hw.ne']
  have hk : kernel s r = M * τ ^ 4 := by
    unfold r M τ q
    rw [kernel_amplitude D hD P hs z h]
    ring
  have hδ (i) : w • d i = a i - e i := by
    change w • P (w⁻¹ • (A x (e i) - A y (e i))) = (A y).symm (A x (e i)) - e i
    rw [← map_smul,smul_inv_smul₀ hw.ne',map_sub]
    change (A y).symm (A x (e i)) - (A y).symm (A y (e i)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hH (u p : E) : w * H u p = M / Real.sqrt s * B u p :=
    scaled_hessian hs hw rfl r v hr hk u p
  have hsum : (∑ i, (H (e i) (e i) - H (a i) (a i))) =
      -(M / Real.sqrt s * ∑ i, (B (d i) (a i) + B (e i) (d i))) := by
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add,← hH,← hH]
    have h₁ : w * H (d i) (a i) = H (a i) (a i) - H (e i) (a i) := by
      rw [← smul_eq_mul,← smul_apply,← map_smul,hδ,
        map_sub,sub_apply]
    have h₂ : w * H (e i) (d i) = H (e i) (a i) - H (e i) (e i) := by
      rw [← smul_eq_mul,← map_smul,hδ,map_sub]
    rw [h₁,h₂]
    ring
  rw [defect_formula e A b hs]
  change weight A y * ((∑ i, (H (e i) (e i) - H (a i) (a i))) -
    fderiv ℝ (kernel s) r (P (b x))) =
    (kernel (D ^ 2 * s) z / Real.sqrt s) * (weight A y * D ^ Module.finrank ℝ E *
      amplitude D P τ q * (τ ^ 3 * inner ℝ v (P (b x)) / 2 -
        ∑ i, (B (d i) (a i) + B (e i) (d i))))
  rw [hsum,scaled_drift (τ := τ) hs hw rfl r v hr hk]
  unfold M
  ring

omit [FiniteDimensional ℝ E] in
private theorem phase_margin {L : ℝ} (hL : 1 ≤ L) (P : E →L[ℝ] E) (τ : ℝ) (q : E)
    (hP : ‖q‖ ≤ L * ‖P q‖) (h : τ + ‖q‖ = 1) :
    1 ≤ 16 * L^2 * phase (2 * L) P τ q := by
  have h₀ : 0 < L := by linarith
  have ha := pow_le_pow_left₀ (norm_nonneg q) hP 2
  have hb : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hc : τ ^ 2 ≤ L ^ 2 * τ ^ 2 := le_mul_of_one_le_left (sq_nonneg τ) hb
  have hd : (τ + ‖q‖)^2 = 1 := by rw [h,one_pow]
  have he : 16 * L^2 * phase (2 * L) P τ q =
      16 * (L^2 * τ^2) + 4 * (L * ‖P q‖)^2 - ‖q‖^2 := by
    unfold phase
    field_simp
    ring
  rw [he]
  nlinarith [sq_nonneg (τ - ‖q‖),sq_nonneg τ,sq_nonneg ‖q‖]

omit [FiniteDimensional ℝ E] in
/-- Globally smooth representative of the normalized amplitude on the
ellipticity region. A uniform positive margin allows the phase to be
modified away from this region without changing the kernel identity. -/
theorem amplitude_global {L : ℝ} (hL : 1 ≤ L) :
    ∃ f : ((E →L[ℝ] E) × ℝ × E) → ℝ, ContDiff ℝ ∞ f ∧
      ∀ (P : E →L[ℝ] E) (τ : ℝ) (q : E),
        ‖q‖ ≤ L * ‖P q‖ → τ + ‖q‖ = 1 → f (P,τ,q) = amplitude (2*L) P τ q := by
  let A := (E →L[ℝ] E) × ℝ × E
  let a := fun p : A => phase (2*L) p.1 p.2.1 p.2.2
  let u := fun p => 1 - 16 * L^2 * a p
  let ψ := fun p => Real.smoothTransition (u p)
  let c := fun p => (1 - ψ p) * a p + ψ p
  have hpos (p : A) : 0 < c p := by
    by_cases ht : a p ≤ 0
    · have hh : 1 ≤ u p := by
        unfold u
        have hmul : 16 * L^2 * a p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) ht
        linarith
      have hψ : ψ p = 1 := Real.smoothTransition.one_of_one_le hh
      simp only [c,hψ,sub_self,zero_mul,zero_add,zero_lt_one]
    · have hψ : ψ p < 1 := by
        apply Real.smoothTransition.lt_one_of_lt_one
        have hL' : 0 < L := by linarith
        exact sub_lt_self _ (mul_pos (by positivity) (lt_of_not_ge ht))
      exact add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr hψ) (lt_of_not_ge ht)) (Real.smoothTransition.nonneg _)
  have hg : ContDiff ℝ ∞ (fun r : ℝ => r⁻¹ ^ 2 * expNegInvGlue r) := by
    convert! expNegInvGlue.contDiff_polynomial_eval_inv_mul
      (n := ⊤) ((Polynomial.X : Polynomial ℝ) ^ 2) using 1
    funext r
    rw [Polynomial.eval_X_pow]
  let g := fun p : A => p.2.1 ^ 2 / c p
  refine ⟨fun p => Real.exp 1 * (c p)⁻¹ ^ 2 * ((g p)⁻¹ ^ 2 * expNegInvGlue (g p)),?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    have hq : ContDiffAt ℝ ∞ (fun p : A => p.2.2) x := contDiffAt_snd.comp x contDiffAt_snd
    have ht : ContDiffAt ℝ ∞ (fun p : A => p.2.1 ^ 2) x :=
      (contDiffAt_fst.comp x contDiffAt_snd).pow 2
    have ha : ContDiffAt ℝ ∞ a x :=
      (ht.add (((contDiffAt_fst.clm_apply hq).norm_sq ℝ).div_const 4)).sub
        ((hq.norm_sq ℝ).div_const _)
    have hp : ContDiffAt ℝ ∞ ψ x := Real.smoothTransition.contDiffAt.comp x
      (contDiffAt_const.sub (contDiffAt_const.mul ha))
    have hc : ContDiffAt ℝ ∞ c x := ((contDiffAt_const.sub hp).mul ha).add hp
    exact (contDiffAt_const.mul ((hc.inv (hpos x).ne').pow 2)).mul
      (hg.contDiffAt.comp x (ht.div hc (hpos x).ne'))
  · intro P τ q hP hq
    have hz : ψ (P,τ,q) = 0 := Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr (phase_margin hL P τ q hP hq))
    simp only [g,c,hz,sub_zero,one_mul,add_zero,a,amplitude]

/-- The spatial derivative after removing the fixed Gaussian and its
inverse square root of time. -/
def normalizedGradient (D : ℝ) (P : E →L[ℝ] E) (τ : ℝ) (q : E) (J : ℝ) :
    E →L[ℝ] ℝ :=
  (-(J * D ^ Module.finrank ℝ E * amplitude D P τ q * τ ^ 3 / 2)) •
    ((innerSL ℝ (P q)).comp P)

theorem gradient_normalized (A : E → E ≃L[ℝ] E) (D : ℝ) (hD : 0 < D)
    {s : ℝ} (hs : 0 < s) (x y : E)
    (h : 0 < phase D (A y).symm.toContinuousLinearMap
      (lagScale s (x-y)) (lagVector s (x-y))) :
    fderiv ℝ (fun z => frozen A s z y) x =
      (kernel (D^2*s) (x-y) / Real.sqrt s) •
        normalizedGradient D (A y).symm.toContinuousLinearMap
          (lagScale s (x-y)) (lagVector s (x-y)) (weight A y) := by
  let P := (A y).symm.toContinuousLinearMap
  let z := x-y
  let w := Real.sqrt s + ‖z‖
  let τ := lagScale s z
  let q := lagVector s z
  let M := kernel (D^2*s) z * D ^ Module.finrank ℝ E * amplitude D P τ q
  have hw : 0 < w := by unfold w; positivity
  have hr : w • P q = P z := by
    change w • P (w⁻¹ • z) = P z
    rw [← map_smul,smul_inv_smul₀ hw.ne']
  have hk : kernel s (P z) = M * τ ^ 4 := by
    unfold M τ q
    rw [kernel_amplitude D hD P hs z h]
    ring
  apply ContinuousLinearMap.ext
  intro u
  rw [frozen_fderiv A hs]
  change weight A y * fderiv ℝ (kernel s) (P z) (P u) =
    ((kernel (D^2*s) z / Real.sqrt s) • normalizedGradient D P τ q (weight A y)) u
  rw [scaled_drift (τ := τ) hs hw rfl (P z) (P q) hr hk]
  simp only [normalizedGradient,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    innerSL_apply_apply,M]
  ring

/-- The scalar coefficient after removing the fixed Gaussian. -/
def normalizedKernel (D : ℝ) (P : E →L[ℝ] E) (τ : ℝ) (q : E) (J : ℝ) : ℝ :=
  J * D ^ Module.finrank ℝ E * amplitude D P τ q * τ ^ 4

theorem frozen_normalized (A : E → E ≃L[ℝ] E) (D : ℝ) (hD : 0 < D)
    {s : ℝ} (hs : 0 < s) (x y : E)
    (h : 0 < phase D (A y).symm.toContinuousLinearMap
      (lagScale s (x-y)) (lagVector s (x-y))) :
    frozen A s x y =
      kernel (D^2*s) (x-y) *
        normalizedKernel D (A y).symm.toContinuousLinearMap
          (lagScale s (x-y)) (lagVector s (x-y)) (weight A y) := by
  change weight A y * kernel s ((A y).symm.toContinuousLinearMap (x-y)) = _
  rw [kernel_amplitude D hD (A y).symm.toContinuousLinearMap hs (x-y) h,
    normalizedKernel]
  ring

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
