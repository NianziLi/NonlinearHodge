import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatGaussianParametrix

noncomputable section
open Filter
open scoped Topology ContDiff RealInnerProductSpace
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Uniform domination by a single Gaussian in the original coordinates. -/
theorem frozen_bound (A : E → E ≃L[ℝ] E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {s : ℝ}, 0 < s → ∀ x y : E,
      |frozen A s x y| ≤ D * kernel (L^2*s) (x-y) := by
  have h₀ : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨J,hJ,hwt⟩ := weight_bound A hi
  refine ⟨J * L ^ Module.finrank ℝ E, by positivity, ?_⟩
  intro s hs x y
  let r := (A y).symm (x-y)
  have hm : ‖A y r‖ ≤ L * ‖r‖ :=
    ((A y).toContinuousLinearMap.le_opNorm r).trans
      (mul_le_mul_of_nonneg_right (ha y) (norm_nonneg _))
  rw [show A y r = x-y from (A y).apply_symm_apply _] at hm
  rw [frozen,abs_mul,abs_of_nonneg (show 0 ≤ weight A y from abs_nonneg _),
    abs_of_nonneg (kernel_nonneg _ _),mul_assoc]
  exact mul_le_mul (hwt y) (kernel_dilate hL hs r (x-y) hm) (kernel_nonneg _ _) hJ

/-- Spatial operator norm estimate. The linear part of the majorant
already suffices for the gradient of the frozen kernel. -/
theorem frozen_gradient_bound (A : E → E ≃L[ℝ] E) {L : ℝ} (hL : 1 ≤ L)
    (ha : ∀ x, ‖(A x).toContinuousLinearMap‖ ≤ L)
    (hi : ∀ x, ‖(A x).symm.toContinuousLinearMap‖ ≤ L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {s : ℝ}, 0 < s → ∀ x y : E,
      ‖fderiv ℝ (fun z => frozen A s z y) x‖ ≤ D * majorant L s (x-y) := by
  have h₀ : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨C,hC,hb⟩ := frozen_bound A hL ha hi
  refine ⟨L^2 * C,by positivity,?_⟩
  intro s hs x y
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by positivity) (majorant_nonneg _ hs _))
  intro v
  let d := x-y
  let r := (A y).symm d
  have hq (u : E) : ‖(A y).symm u‖ ≤ L * ‖u‖ :=
    ((A y).symm.toContinuousLinearMap.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (hi y) (norm_nonneg _))
  have hr : |inner ℝ r ((A y).symm v)| ≤ L^2 * ‖d‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hq d) (hq v) (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  have he : fderiv ℝ (fun z => frozen A s z y) x v =
      -(inner ℝ r ((A y).symm v) / (2*s)) * frozen A s x y := by
    rw [frozen_fderiv A hs, kernel_deriv hs, frozen]
    dsimp [r,d]
    ring
  rw [he,Real.norm_eq_abs,abs_mul,abs_neg,abs_div,abs_of_pos (show 0 < 2*s by positivity)]
  have hk := kernel_nonneg (L^2*s) d
  calc
    _ ≤ (L^2 * ‖d‖ * ‖v‖ / s) * (C * kernel (L^2*s) d) :=
      mul_le_mul (div_le_div₀ (by positivity) hr hs (by linarith)) (hb hs x y)
        (abs_nonneg _) (by positivity)
    _ = L^2 * C * (‖d‖ / s * kernel (L^2*s) d) * ‖v‖ := by ring
    _ ≤ L^2 * C * majorant L s (x-y) * ‖v‖ := by
      unfold majorant
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hk)
        (by positivity)) (norm_nonneg _)

/-- The full linear functional varies continuously in time, center,
and integration variable at each strictly positive time. -/
theorem frozen_gradient_continuous (A : E → E ≃L[ℝ] E)
    (ha : Continuous (fun x => (A x).toContinuousLinearMap))
    {s : ℝ} (hs : 0 < s) (x y : E) :
    ContinuousAt (fun p : ℝ × E × E =>
      fderiv ℝ (fun z => frozen A p.1 z p.2.2) p.2.1) (s,x,y) := by
  let r := fun p : ℝ × E × E => (A p.2.2).symm (p.2.1-p.2.2)
  have hi : Continuous (fun p : ℝ × E × E => (A p.2.2).symm.toContinuousLinearMap) :=
    (inverseFrame_continuous A ha).comp continuous_snd.snd
  have hr : Continuous r := hi.clm_apply (continuous_snd.fst.sub continuous_snd.snd)
  have hw : Continuous (fun p : ℝ × E × E => weight A p.2.2) :=
    (weight_continuous A ha).comp continuous_snd.snd
  let u := r (s,x,y)
  have hh : ContDiffAt ℝ ∞
      (Function.uncurry (fun p : E × ℝ => kernel (E := E) p.2)) ((u,s),u) := by
    have hp : ContDiffAt ℝ ∞ (fun q : (E × ℝ) × E => (q.2,q.1.2)) ((u,s),u) :=
      contDiffAt_snd.prodMk contDiffAt_fst.snd
    have hq := (kernel_smooth hs u).comp ((u,s),u) hp
    exact hq
  have hd : ContDiffAt ℝ ∞ (fun p : E × ℝ => fderiv ℝ (kernel p.2) p.1) (u,s) :=
    hh.fderiv contDiffAt_fst (by simp)
  have hd' : ContinuousAt (fun p : ℝ × E × E => fderiv ℝ (kernel p.1) (r p)) (s,x,y) :=
    hd.continuousAt.comp (f := fun p => (r p,p.1))
      ((hr.prodMk continuous_fst).continuousAt (x := (s,x,y)))
  apply (hw.continuousAt.smul (hd'.clm_comp hi.continuousAt)).congr
  have h : ∀ᶠ p : ℝ × E × E in 𝓝 (s,x,y), 0 < p.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds hs)
  filter_upwards [h] with p hp
  ext v
  exact (frozen_fderiv A hp p.2.1 p.2.2 v).symm

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
