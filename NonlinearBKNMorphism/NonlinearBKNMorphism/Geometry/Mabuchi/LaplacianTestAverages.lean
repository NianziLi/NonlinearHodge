import NonlinearBKNMorphism.Geometry.KahlerFibrations.KahlerVolumeDensity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson

set_option synthInstance.maxHeartbeats 250000


/- Local regularity of a weak potential. Instead of invoking smooth
   solvability of a Poisson equation, use compactly supported means.
   We work with the chart's own real frame and Haar measure. -/

abbrev Index (n : ℕ) := Fin n × Bool

variable {n : ℕ}

def component (i : Index n) : Coord n →L[ℝ] ℝ :=
  ((realFrame n).coord i).toContinuousLinearMap

lemma component_basis (i j : Index n) :
    component i (realFrame n j) = if j = i then 1 else 0 := by
  change (realFrame n).repr (realFrame n j) i = _
  rw [Module.Basis.repr_self,Finsupp.single_apply]

def sqRadius (x : Coord n) := ∑ i, (component i x)^2

lemma radius_smooth (n : ℕ) : ContDiff ℝ ∞ (sqRadius (n := n)) := by
  unfold sqRadius
  apply ContDiff.sum
  intro i _
  exact (component i).contDiff.pow 2

lemma radius_derivative (x : Coord n) (i : Index n) :
    fderiv ℝ sqRadius x (realFrame n i) = 2 * component i x := by
  have h1 : DifferentiableAt ℝ (sqRadius (n := n)) x :=
    (radius_smooth n).differentiable (by simp) x
  let e := realFrame n i
  have hy : HasDerivAt (fun t : ℝ => x + t • e) e (0 : ℝ) := by
    have h := (hasDerivAt_const (0 : ℝ) x).add
      ((hasDerivAt_id (0 : ℝ)).smul (hasDerivAt_const 0 e))
    simp at h
    exact h
  have hline : HasDerivAt (fun t : ℝ => sqRadius (x + t • e)) (fderiv ℝ sqRadius x e) 0 := by
    have hh : HasFDerivAt sqRadius (fderiv ℝ sqRadius x) (x + (0 : ℝ) • e) := by
      simpa only [zero_smul,add_zero] using h1.hasFDerivAt
    exact hh.comp_hasDerivAt (0 : ℝ) hy
  have he (t : ℝ) : sqRadius (x + t • e) =
      sqRadius x + 2 * component i x * t + t * t := by
    have h (j : Index n) : component j (x + t • e) ^ 2 =
        component j x ^ 2 + if i = j then 2 * component i x * t + t * t else 0 := by
      rw [map_add,map_smul,smul_eq_mul,component_basis]
      by_cases hij : i = j
      · subst j
        simp only [eq_self,if_true]
        ring
      · simp only [if_neg hij]
        ring
    unfold sqRadius
    simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    ring
  have hi := hasDerivAt_id (0 : ℝ)
  have h := ((hasDerivAt_const (0 : ℝ) (sqRadius x)).add
    (hi.const_mul (2 * component i x))).add (hi.mul hi)
  simp only [id_eq,zero_mul,mul_zero,mul_one,add_zero,zero_add] at h
  apply hline.unique
  exact h.congr_of_eventuallyEq (Eventually.of_forall he)

def weight (r : ℝ) (x : Coord n) : ℝ := expNegInvGlue (r^2 - sqRadius x)

def kernel (r : ℝ) (x : Coord n) : ℝ :=
  2 * (((r^2 - sqRadius x)⁻¹)^2 * expNegInvGlue (r^2 - sqRadius x))

lemma weight_smooth (n : ℕ) (r : ℝ) : ContDiff ℝ ∞ (weight (n := n) r) := by
  have h : ContDiff ℝ ∞ (fun x : Coord n => r^2 - sqRadius x) :=
    contDiff_const.sub (radius_smooth n)
  exact expNegInvGlue.contDiff.comp h

lemma kernel_smooth (n : ℕ) (r : ℝ) : ContDiff ℝ ∞ (kernel (n := n) r) := by
  have h : ContDiff ℝ ∞ (fun x : Coord n => r^2 - sqRadius x) :=
    contDiff_const.sub (radius_smooth n)
  have hd : ContDiff ℝ ∞ (fun y : ℝ => (y⁻¹)^2 * expNegInvGlue y) := by
    have h := expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤)
      ((Polynomial.X : Polynomial ℝ)^2)
    have he (y : ℝ) : Polynomial.eval (y⁻¹) ((Polynomial.X : Polynomial ℝ)^2) = (y⁻¹)^2 := by
      rw [Polynomial.eval_pow,Polynomial.eval_X]
    simp only [he] at h
    exact h
  exact contDiff_const.mul (hd.comp h)

lemma weight_slope (r : ℝ) (x : Coord n) (i : Index n) :
    fderiv ℝ (weight r) x (realFrame n i) = -kernel r x * component i x := by
  have hs := ((radius_smooth n).differentiable (by simp) x).hasFDerivAt
  have h : HasFDerivAt (fun y => r^2 - sqRadius y) (-(fderiv ℝ sqRadius x)) x :=
    hs.const_sub (r^2)
  have hd : HasDerivAt expNegInvGlue (((r^2 - sqRadius x)⁻¹)^2 *
      expNegInvGlue (r^2 - sqRadius x)) (r^2 - sqRadius x) := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (r^2 - sqRadius x)
  have hh := (hd.comp_hasFDerivAt x h).fderiv
  change fderiv ℝ (expNegInvGlue ∘ (fun y => r^2 - sqRadius y)) x (realFrame n i) = _
  rw [hh]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.neg_apply,
    radius_derivative,kernel]
  ring

def frameBound (n : ℕ) := 1 + ∑ i, ‖realFrame n i‖

lemma frameBound_pos (n : ℕ) : 0 < frameBound n :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun i _ => norm_nonneg _))

lemma radius_bound {r : ℝ} (hr : 0 < r) {x : Coord n} (hx : sqRadius x ≤ r^2) :
    ‖x‖ ≤ frameBound n * r := by
  let b := realFrame n
  have hc (i) : |component i x| ≤ r := by
    have h : (component i x)^2 ≤ r^2 :=
      (Finset.single_le_sum (f := fun j => (component j x)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hx
    by_contra! he
    have hlt := pow_lt_pow_left₀ he hr.le (by decide : (2 : ℕ) ≠ 0)
    rw [sq_abs] at hlt
    exact hlt.not_ge h
  calc
    _ = ‖∑ i, b.repr x i • b i‖ := by rw [b.sum_repr]
    _ ≤ ∑ i, ‖b.repr x i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖b i‖ * r := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs,mul_comm]
      exact mul_le_mul_of_nonneg_left (hc i) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left one_pos.le) hr.le

lemma kernel_support {r : ℝ} (hr : 0 < r) {x : Coord n}
    (hx : x ∉ closedBall (0 : Coord n) (frameBound n * r)) :
    weight r x = 0 ∧ kernel r x = 0 := by
  have hn : r^2 - sqRadius x ≤ 0 := by
    by_contra! h
    exact hx (mem_closedBall_zero_iff.mpr (radius_bound hr (sub_pos.mp h).le))
  simp only [weight,kernel,expNegInvGlue.zero_of_nonpos hn,mul_zero,and_self]

lemma kernel_mass {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < ∫ x, kernel r x ∂chartLebesgue n := by
  have hc := (kernel_smooth n r).continuous
  have hi : Integrable (kernel r) (chartLebesgue n) :=
    (hc.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (frameBound n * r))).integrable_of_forall_notMem_eq_zero
      (fun _ hx => (kernel_support hr hx).2)
  have hn (x : Coord n) : 0 ≤ kernel r x := mul_nonneg (by norm_num)
    (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))
  have hp : 0 < kernel r (0 : Coord n) := by
    simp only [kernel,sqRadius,map_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,Finset.sum_const_zero,sub_zero]
    exact mul_pos (by norm_num) (mul_pos (pow_pos (inv_pos.mpr (pow_pos hr _)) _)
      (expNegInvGlue.pos_of_pos (pow_pos hr _)))
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (frameBound n * r)) (fun _ hx => by
        by_contra h
        exact hx (kernel_support hr h).2)) hn hp.ne'

section Calculus

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P]
  {μ : Measure P} [IsLocallyFiniteMeasure μ]

def direction (v : E) (f : E → ℝ) (z : E) := fderiv ℝ f z v

lemma smooth_direction (v : E) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (direction v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma smooth_param_direction (v : E) {F : E → P → ℝ}
    (hF : ContDiff ℝ ∞ F.uncurry) :
    ContDiff ℝ ∞ (fun p : E × P => direction v (fun z => F z p.2) p.1) := by
  have he : (fun p : E × P => direction v (fun z => F z p.2) p.1) =
      direction (v,0) F.uncurry := by
    funext p
    have h : HasFDerivAt (fun y : E => (y,p.2))
        ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] P)) p.1 :=
      (ContinuousLinearMap.id ℝ E).hasFDerivAt.prodMk (hasFDerivAt_const _ _)
    have hd := ((hF.differentiable (by simp) (p.1,p.2)).hasFDerivAt.comp p.1 h).fderiv
    exact DFunLike.congr_fun hd v
  rw [he]
  exact smooth_direction _ hF

lemma direction_integral {K : Set P} (hk : IsCompact K) (v : E)
    {F : E → P → ℝ} (hF : ContDiff ℝ ∞ F.uncurry) (z : E) :
    direction v (fun y => ∫ x in K, F y x ∂μ) z =
      ∫ x in K, direction v (fun y => F y x) z ∂μ := by
  have hd := hasFDerivAt_integral_of_contDiffOn (f := F)
    (univ_mem : Set.univ ∈ 𝓝 z) hk (hk.measure_lt_top (μ := μ)).ne (Set.Subset.refl K)
    (hF.of_le (by simp)).contDiffOn
  let D := fun x => fderiv ℝ (fun y => F y x) z
  have hc : Continuous D := by
    have h : Continuous (fun x : P => fderiv ℝ (Function.uncurry F) (z,x)) :=
      (hF.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)
    let L := (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] P)
    have he : D = fun x => (fderiv ℝ F.uncurry (z,x)).comp L := by
      funext x
      have hl : HasFDerivAt (fun y : E => (y,x)) L z :=
        (ContinuousLinearMap.id ℝ E).hasFDerivAt.prodMk (hasFDerivAt_const _ _)
      exact ((hF.differentiable (by simp) (z,x)).hasFDerivAt.comp z hl).fderiv
    rw [he]
    exact h.clm_comp continuous_const
  have hi : Integrable D (μ.restrict K) := hc.continuousOn.integrableOn_compact hk
  unfold direction
  rw [hd.fderiv]
  exact ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hi).symm

lemma affineD (z v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => z + s • v) v t := by
  have h := (hasDerivAt_const t z).add
    ((hasDerivAt_id t).smul (hasDerivAt_const t v))
  simp at h
  exact h

end Calculus

def flatLaplace (f : Coord n → ℝ) (z : Coord n) :=
  ∑ i, direction (realFrame n i) (direction (realFrame n i) f) z

lemma laplace_smooth {f : Coord n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (flatLaplace f) := by
  unfold flatLaplace
  apply ContDiff.sum
  intro i _
  exact smooth_direction _ (smooth_direction _ hf)

def region (n : ℕ) (r : ℝ) := closedBall (0 : Coord n) (frameBound n * r)
lemma region_compact (n : ℕ) (r : ℝ) : IsCompact (region n r) := isCompact_closedBall _ _

private lemma weight_ibp {r : ℝ} (hr : 0 < r) {g : Coord n → ℝ}
    (hg : ContDiff ℝ ∞ g) (i : Index n) :
    (∫ x in region n r, kernel r x * component i x * g x ∂chartLebesgue n) =
      ∫ x in region n r, weight r x * direction (realFrame n i) g x ∂chartLebesgue n := by
  let K := region n r
  have hk := region_compact n r
  have h1 : Continuous (fun x => kernel r x * component i x * g x) :=
    ((kernel_smooth n r).continuous.mul (component i).continuous).mul hg.continuous
  have h2 : Continuous (fun x => weight r x * direction (realFrame n i) g x) :=
    (weight_smooth n r).continuous.mul (smooth_direction _ hg).continuous
  have hz1 (x) (hx : x ∉ K) : kernel r x * component i x * g x = 0 := by
    rw [(kernel_support hr hx).2,zero_mul,zero_mul]
  have hz2 (x) (hx : x ∉ K) : weight r x * direction (realFrame n i) g x = 0 := by
    rw [(kernel_support hr hx).1,zero_mul]
  have h12 : Integrable (fun x => weight r x * g x) (chartLebesgue n) :=
    (((weight_smooth n r).continuous.mul hg.continuous).continuousOn.integrableOn_compact
      hk).integrable_of_forall_notMem_eq_zero (fun x hx => by rw [Pi.mul_apply,(kernel_support hr hx).1,zero_mul])
  have h21 : Integrable (fun x => weight r x * fderiv ℝ g x (realFrame n i)) (chartLebesgue n) :=
    (h2.continuousOn.integrableOn_compact hk).integrable_of_forall_notMem_eq_zero hz2
  have h11 : Integrable (fun x => fderiv ℝ (weight r) x (realFrame n i) * g x) (chartLebesgue n) := by
    simp only [weight_slope,neg_mul]
    exact ((h1.continuousOn.integrableOn_compact hk).integrable_of_forall_notMem_eq_zero hz1).neg
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h11 h21 h12
    (fun x _ => (weight_smooth n r).differentiable (by simp) x)
    (fun x _ => hg.differentiable (by simp) x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz2]
  simp only [weight_slope,neg_mul,integral_neg,neg_neg] at hh
  exact hh.symm

def mean (r : ℝ) (f : Coord n → ℝ) (z : Coord n) (t : ℝ) :=
  ∫ x in region n r, kernel r x * f (z + t • x) ∂chartLebesgue n

def remainder (r : ℝ) (f : Coord n → ℝ) (z : Coord n) (t : ℝ) :=
  ∫ x in region n r, weight r x * (t * f (z + t • x)) ∂chartLebesgue n

lemma mean_smooth (r : ℝ) {f : Coord n → ℝ} (hf : ContDiff ℝ ∞ f) (z : Coord n) :
    ContDiff ℝ ∞ (mean r f z) := by
  let F := fun t : ℝ => fun x : Coord n => kernel r x * f (z + t • x)
  have h : ContDiff ℝ ∞ F.uncurry := by
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × Coord n => kernel r p.2) :=
      (kernel_smooth n r).comp contDiff_snd
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × Coord n => z + p.1 • p.2) :=
      contDiff_const.add (contDiff_fst.smul contDiff_snd)
    exact h1.mul (hf.comp h2)
  have hk := region_compact n r
  exact h.parametric_integral hk (Set.Subset.refl _) hk.measure_lt_top.ne

lemma mean_slope (r : ℝ) {f : Coord n → ℝ} (hf : ContDiff ℝ ∞ f) (z : Coord n) (t : ℝ) :
    HasDerivAt (mean r f z)
      (∫ x in region n r, kernel r x * fderiv ℝ f (z + t • x) x ∂chartLebesgue n) t := by
  let F := fun t : ℝ => fun x : Coord n => kernel r x * f (z + t • x)
  have h : ContDiff ℝ ∞ F.uncurry := by
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × Coord n => kernel r p.2) :=
      (kernel_smooth n r).comp contDiff_snd
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × Coord n => z + p.1 • p.2) :=
      contDiff_const.add (contDiff_fst.smul contDiff_snd)
    exact h1.mul (hf.comp h2)
  have h1 : HasDerivAt (mean r f z) (direction 1 (mean r f z) t) t :=
    ((mean_smooth r hf z).differentiable (by simp) t).hasFDerivAt.hasDerivAt
  have h2 : direction 1 (mean r f z) t =
      ∫ x in region n r, direction 1 (fun s => F s x) t ∂chartLebesgue n :=
    direction_integral (region_compact n r) 1 h t
  have h3 (x : Coord n) :
      direction 1 (fun s => F s x) t = kernel r x * fderiv ℝ f (z + t • x) x := by
    have hd := (((hf.differentiable (by simp) (z + t • x)).hasFDerivAt.comp_hasDerivAt
      t (affineD z x t)).const_mul (kernel r x)).deriv
    exact hd
  simp only [h3] at h2
  rw [← h2]
  exact h1

lemma frame_expand (D : Coord n →L[ℝ] ℝ) (x : Coord n) :
    D x = ∑ i, component i x * D (realFrame n i) := by
  let b := realFrame n
  calc
    D x = D (∑ i, b.repr x i • b i) := congrArg D (b.sum_repr x).symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]; rfl

lemma dilate_slope {f : Coord n → ℝ} (hf : ContDiff ℝ ∞ f) (z x a : Coord n) (t : ℝ) :
    direction a (fun y => f (z + t • y)) x = t * direction a f (z + t • x) := by
  have h : HasFDerivAt (fun y : Coord n => z + t • y)
      (t • ContinuousLinearMap.id ℝ (Coord n)) x :=
    ((ContinuousLinearMap.id ℝ (Coord n)).hasFDerivAt.const_smul t).const_add z
  have hd := ((hf.differentiable (by simp) (z + t • x)).hasFDerivAt.comp x h).fderiv
  have he : direction a (fun y => f (z + t • y)) x =
      fderiv ℝ f (z + t • x) (t • a) := DFunLike.congr_fun hd a
  rw [he,map_smul,smul_eq_mul]
  rfl

theorem derivative_of_mean {r : ℝ} (hr : 0 < r) {f : Coord n → ℝ}
    (hf : ContDiff ℝ ∞ f) (z : Coord n) (t : ℝ) :
    HasDerivAt (mean r f z) (remainder r (flatLaplace f) z t) t := by
  let K := region n r
  let e := realFrame n
  let G := fun i x => direction (e i) f (z + t • x)
  let H := fun i x => direction (e i) (direction (e i) f) (z + t • x)
  have hmove : ContDiff ℝ ∞ (fun x : Coord n => z + t • x) :=
    contDiff_const.add ((contDiff_const (c := t)).smul contDiff_id)
  have hG (i) : ContDiff ℝ ∞ (G i) := (smooth_direction _ hf).comp hmove
  have hH (i) : ContDiff ℝ ∞ (H i) := (smooth_direction _ (smooth_direction _ hf)).comp hmove
  let p := fun i x => kernel r x * component i x * G i x
  let q := fun i x => weight r x * (t * H i x)
  have hp (i) : Integrable (p i) ((chartLebesgue n).restrict K) :=
    (((kernel_smooth n r).continuous.mul (component i).continuous).mul
      (hG i).continuous).continuousOn.integrableOn_compact (region_compact n r)
  have hq (i) : Integrable (q i) ((chartLebesgue n).restrict K) :=
    ((weight_smooth n r).continuous.mul
      (continuous_const.mul (hH i).continuous)).continuousOn.integrableOn_compact (region_compact n r)
  have he (i) : (∫ x in K, p i x ∂chartLebesgue n) = ∫ x in K, q i x ∂chartLebesgue n := by
    refine (weight_ibp hr (hG i) i).trans ?_
    apply integral_congr_ae
    exact ae_of_all _ (fun x => congrArg (fun w => weight r x * w)
      (dilate_slope (smooth_direction (e i) hf) z x (e i) t))
  have hsum (x : Coord n) :
      kernel r x * fderiv ℝ f (z + t • x) x = ∑ i, p i x := by
    rw [frame_expand,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  have hsum' (x : Coord n) :
      weight r x * (t * flatLaplace f (z + t • x)) = ∑ i, q i x := by
    rw [flatLaplace,Finset.mul_sum,Finset.mul_sum]
  have h := mean_slope r hf z t
  simp only [hsum] at h
  unfold remainder
  simp only [hsum']
  have hi : (∫ x in K, ∑ i, p i x ∂chartLebesgue n) =
      ∫ x in K, ∑ i, q i x ∂chartLebesgue n := by
    rw [integral_finsetSum (f := p) Finset.univ (fun i _ => hp i),
      integral_finsetSum (f := q) Finset.univ (fun i _ => hq i)]
    exact Finset.sum_congr rfl (fun i _ => he i)
  rw [← hi]
  exact h

lemma remainder_smooth (r : ℝ) {f : Coord n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (remainder r f).uncurry := by
  let F := fun p : Coord n × ℝ => fun x =>
    weight r x * (p.2 * f (p.1 + p.2 • x))
  have h : ContDiff ℝ ∞ F.uncurry := by
    have h1 : ContDiff ℝ ∞ (fun p : (Coord n × ℝ) × Coord n => weight r p.2) :=
      (weight_smooth n r).comp contDiff_snd
    have ht : ContDiff ℝ ∞ (fun p : (Coord n × ℝ) × Coord n => p.1.2) :=
      contDiff_snd.comp contDiff_fst
    have hz : ContDiff ℝ ∞ (fun p : (Coord n × ℝ) × Coord n => p.1.1) :=
      contDiff_fst.comp contDiff_fst
    exact h1.mul (ht.mul (hf.comp (hz.add (ht.smul contDiff_snd))))
  have hk := region_compact n r
  exact h.parametric_integral hk (Set.Subset.refl _) hk.measure_lt_top.ne

def correction (r : ℝ) (f : Coord n → ℝ) (z : Coord n) :=
  ∫ t in Icc (0 : ℝ) 1, remainder r f z t

lemma correction_smooth (r : ℝ) {f : Coord n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (correction r f) :=
  (remainder_smooth r hf).parametric_integral isCompact_Icc (Set.Subset.refl _)
    isCompact_Icc.measure_lt_top.ne

lemma correction_direction (r : ℝ) {f : Coord n → ℝ} (hf : ContDiff ℝ ∞ f) (v : Coord n) :
    direction v (correction r f) = correction r (direction v f) := by
  funext z
  unfold correction
  rw [direction_integral isCompact_Icc v (remainder_smooth r hf)]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  let F := fun y x : Coord n => weight r x * (t * f (y + t • x))
  have h : ContDiff ℝ ∞ F.uncurry := by
    have h1 : ContDiff ℝ ∞ (fun p : Coord n × Coord n => weight r p.2) :=
      (weight_smooth n r).comp contDiff_snd
    have h2 : ContDiff ℝ ∞ (fun p : Coord n × Coord n => p.1 + t • p.2) :=
      contDiff_fst.add ((contDiff_const (c := t)).smul contDiff_snd)
    exact h1.mul (contDiff_const.mul (hf.comp h2))
  change direction v (fun y => ∫ x in region n r, F y x ∂chartLebesgue n) z = _
  rw [direction_integral (region_compact n r) v h]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have hmove : HasFDerivAt (fun y : Coord n => y + t • x)
      (ContinuousLinearMap.id ℝ (Coord n)) z :=
    (ContinuousLinearMap.id ℝ (Coord n)).hasFDerivAt.add_const _
  have hd := ((hf.differentiable (by simp) (z + t • x)).hasFDerivAt.comp z hmove)
  have hd' := ((hd.const_smul t).const_smul (weight r x)).fderiv
  exact DFunLike.congr_fun hd' v

private lemma time_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ → ℝ) (h : ContDiff ℝ ∞ F.uncurry) (z : E) : Continuous (F z) :=
  h.continuous.comp ((continuous_const (y := z)).prodMk (show Continuous (id : ℝ → ℝ) from continuous_id))

lemma correction_sum {ι : Type*} [Fintype ι] (r : ℝ) {f : ι → Coord n → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (z : Coord n) :
    correction r (fun y => ∑ i, f i y) z = ∑ i, correction r (f i) z := by
  have he (t : ℝ) : remainder r (fun y => ∑ i, f i y) z t =
      ∑ i, remainder r (f i) z t := by
    have hi (i) : Integrable (fun x : Coord n => weight r x * (t * f i (z + t • x)))
        ((chartLebesgue n).restrict (region n r)) :=
      by
        have hm : Continuous (fun x : Coord n => z + t • x) :=
          continuous_const.add ((continuous_const (y := t)).smul continuous_id)
        have hg : Continuous (fun x : Coord n => t * f i (z + t • x)) :=
          continuous_const.mul ((hf i).continuous.comp hm)
        exact ((weight_smooth n r).continuous.mul hg).continuousOn.integrableOn_compact
          (region_compact n r)
    unfold remainder
    simp only [Finset.mul_sum]
    exact integral_finsetSum (f := fun i x => weight r x * (t * f i (z + t • x)))
      Finset.univ (fun i _ => hi i)
  have htime (i) : Continuous (remainder r (f i) z) :=
    time_continuous (remainder r (f i)) (remainder_smooth r (hf i)) z
  unfold correction
  simp only [he]
  exact integral_finsetSum (f := fun i => remainder r (f i) z) Finset.univ
    (fun i _ => (htime i).continuousOn.integrableOn_compact isCompact_Icc)

lemma correction_laplace (r : ℝ) {f : Coord n → ℝ} (hf : ContDiff ℝ ∞ f) (z : Coord n) :
    flatLaplace (correction r f) z = correction r (flatLaplace f) z := by
  unfold flatLaplace
  simp only [correction_direction r hf, correction_direction r (smooth_direction _ hf)]
  exact (correction_sum r (fun i => smooth_direction (realFrame n i)
    (smooth_direction (realFrame n i) hf)) z).symm

theorem mean_laplace_identity {r : ℝ} (hr : 0 < r) {f : Coord n → ℝ}
    (hf : ContDiff ℝ ∞ f) (z : Coord n) :
    flatLaplace (correction r f) z =
      mean r f z 1 - (∫ x, kernel r x ∂chartLebesgue n) * f z := by
  have hc : Continuous (remainder r (flatLaplace f) z) :=
    time_continuous (remainder r (flatLaplace f)) (remainder_smooth r (laplace_smooth hf)) z
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t _ => derivative_of_mean hr hf z t)
    (hc.intervalIntegrable 0 1)
  have h0 : mean r f z 0 = (∫ x, kernel r x ∂chartLebesgue n) * f z := by
    simp only [mean,zero_smul,add_zero,integral_mul_const]
    have hz (x : Coord n) (hx : x ∉ region n r) : kernel r x = 0 := (kernel_support hr hx).2
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  rw [h0,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc] at he
  rw [correction_laplace r hf]
  exact he

lemma correction_support {r b : ℝ} (hsize : frameBound n * r ≤ b)
    {p : Coord n} {f : Coord n → ℝ} (hs : tsupport f ⊆ closedBall p b) :
    tsupport (correction r f) ⊆ closedBall p (b+b) := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra hn
  have he (x) (hx : x ∈ region n r) (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      f (z + t • x) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have hb := mem_closedBall.mp (hs hm)
    have hx' : ‖x‖ ≤ b := (mem_closedBall_zero_iff.mp hx).trans hsize
    have ht' : ‖t‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg ht.1]; exact ht.2
    have hdist : dist z (z + t • x) ≤ b := by
      rw [dist_self_add_right,norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans hx'
    exact hn (mem_closedBall.mpr ((dist_triangle z (z + t • x) p).trans (add_le_add hdist hb)))
  apply hz
  unfold correction
  refine Eq.trans ?_ (integral_zero (μ := volume.restrict (Icc (0 : ℝ) 1)) ℝ ℝ)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change (∫ x in region n r, weight r x * (t * f (z + t • x)) ∂chartLebesgue n) = 0
  refine Eq.trans ?_ (integral_zero (μ := (chartLebesgue n).restrict (region n r)) (Coord n) ℝ)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (region_compact n r).measurableSet] with x hx
  rw [he x hx t ht,mul_zero,mul_zero]

/-- A compactly supported correction to the identity by a smooth kernel.
    It commutes with the ordinary flat Laplacian on the chart.  In
    particular, its use as a distributional test requires no boundary
    values and no a priori regularity of the weak solution. -/
theorem test_mean_formula {p : Coord n} {b : ℝ} (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ frameBound n * r ≤ b ∧
      0 < (∫ x, kernel r x ∂chartLebesgue n) ∧
      ∀ ψ : Coord n → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ closedBall p b →
        ContDiff ℝ ∞ (correction r ψ) ∧
        tsupport (correction r ψ) ⊆ closedBall p (b+b) ∧
        ∀ z, flatLaplace (correction r ψ) z =
          mean r ψ z 1 - (∫ x, kernel r x ∂chartLebesgue n) * ψ z := by
  let r := b / frameBound n
  have hr : 0 < r := div_pos hb (frameBound_pos n)
  have hsize : frameBound n * r ≤ b := by
    unfold r
    rw [mul_comm,div_mul_cancel₀ b (frameBound_pos n).ne']
  exact ⟨r,hr,hsize,kernel_mass hr n,
    fun ψ hψ hs => ⟨correction_smooth r hψ,correction_support hsize hs,mean_laplace_identity hr hψ⟩⟩

end ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson
end
