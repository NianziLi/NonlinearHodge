import ComplexFiberBundle.Geometry.Mabuchi.BergmanPlaneJet
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff ComplexConjugate InnerProductSpace
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman
set_option maxHeartbeats 2400000

variable {n : ℕ}

namespace Plane

open Complex
variable {u w : ℂ → ℝ}

theorem levi_sub (h : ContDiffAt ℝ 2 u 0) (k : ContDiffAt ℝ 2 w 0) :
    leviT (fun t => u t - w t) 0 = leviT u 0 - leviT w 0 := by
  rw [levi ((jet h 1).sub (jet k 1)) ((jet h I).sub (jet k I)),
    levi (jet h 1) (jet h I),levi (jet k 1) (jet k I)]
  ring

theorem levi_add (h : ContDiffAt ℝ 2 u 0) (k : ContDiffAt ℝ 2 w 0) :
    leviT (fun t => u t + w t) 0 = leviT u 0 + leviT w 0 := by
  rw [levi ((jet h 1).add (jet k 1)) ((jet h I).add (jet k I)),
    levi (jet h 1) (jet h I),levi (jet k 1) (jet k I)]
  ring

theorem affine (v F H : ℂ) :
    Jet v (fun t => ‖F + t * H‖^2)
      (2 * (F.re * (v * H).re + F.im * (v * H).im)) (2 * ‖v * H‖^2) := by
  have ha : Jet v (fun t => (F + t * H).re) (v * H).re 0 := by
    have p := (con v F.re).add (((linear v reCLM).mul (con v H.re)).sub
      ((linear v imCLM).mul (con v H.im)))
    simpa [Complex.add_re,Complex.mul_re,mul_comm] using p
  have hb : Jet v (fun t => (F + t * H).im) (v * H).im 0 := by
    have p := (con v F.im).add (((linear v reCLM).mul (con v H.im)).add
      ((linear v imCLM).mul (con v H.re)))
    simpa [Complex.add_im,Complex.mul_im,mul_comm,add_comm] using p
  have p := (ha.mul ha).add (hb.mul hb)
  simp only [zero_mul,add_zero] at p
  rw [show 2 * (F.re * (v * H).re + F.im * (v * H).im) =
      F.re * (v * H).re + F.re * (v * H).re + (F.im * (v * H).im + F.im * (v * H).im) by ring]
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  convert p using 1
  ring

theorem affine_exp (h : ContDiffAt ℝ 2 u 0) (F H : ℂ) :
    leviT (fun t => ‖F + t * H‖^2 * Real.exp (-u t)) 0 =
      (‖H - dt u 0 * F‖^2 - leviT u 0 * ‖F‖^2) * Real.exp (-u 0) := by
  rw [levi ((affine 1 F H).mul (jet h 1).neg.exp) ((affine I F H).mul (jet h I).neg.exp),
    levi (jet h 1) (jet h I)]
  change _ = (‖H - (((d 1 u 0 : ℂ) - I * (d I u 0 : ℂ))/2) * F‖^2 - _) * _
  simp [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im]
  ring

theorem levi_log_formula (h : ContDiffAt ℝ 2 u 0) (hp : 0 < u 0) :
    leviT (fun t => Real.log (u t)) 0 =
    leviT u 0 / u 0 - ((d 1 u 0)^2 + (d I u 0)^2) / (4 * (u 0)^2) := by
  let l t := Real.log (u t)
  have hl : ContDiffAt ℝ 2 l 0 := h.log hp.ne'
  have he : u =ᶠ[𝓝 (0 : ℂ)] fun t => Real.exp (l t) :=
    (h.continuousAt.eventually (lt_mem_nhds hp)).mono fun _ h => (Real.exp_log h).symm
  have j (v : ℂ) := (jet hl v).exp.congr he
  rw [levi (jet hl 1) (jet hl I),levi (j 1) (j I),(j 1).first,(j I).first,
    ← he.eq_of_nhds]
  field_simp
  ring

theorem affine_log_zero (H : ℂ) :
    leviT (fun t => Real.log (‖1 + t * H‖^2)) 0 = 0 := by
  have h := affine 1 1 H
  have k := affine I 1 H
  rw [levi_log_formula h.smooth (by simp),levi h k,h.first,k.first]
  simp [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

end Plane

open Plane

theorem logVariation {u : ℂ → ℝ} (h : ContDiffAt ℝ 2 u 0) (hp : 0 < u 0) :
    ContDiffAt ℝ 2 (fun t => Real.log (u t)) 0 ∧
      leviT (fun t => Real.log (u t)) 0 ≤ leviT u 0 / u 0 := by
  refine ⟨h.log hp.ne',?_⟩
  rw [levi_log_formula h hp]
  exact sub_le_self _ (by positivity)

theorem logTouchVariation {u : ℂ → ℝ} (h : ContDiffAt ℝ 2 u 0) (hp : 0 < u 0)
    (hs : leviT u 0 ≤ 0) (H : ℂ) :
    ContDiffAt ℝ 2 (fun t => Real.log (‖1 + t * H‖^2) - Real.log (u t)) 0 ∧
    0 ≤ leviT (fun t => Real.log (‖1 + t * H‖^2) - Real.log (u t)) 0 := by
  obtain ⟨hl,he⟩ := logVariation h hp
  have ha := (affine 1 1 H).smooth.log (by simp)
  refine ⟨ha.sub hl,?_⟩
  rw [levi_sub ha hl,affine_log_zero]
  exact sub_nonneg.mpr (he.trans (div_nonpos_of_nonpos_of_nonneg hs hp.le))


namespace Plane

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℂ → E → ℝ}

def along (v : ℂ) (F : ℂ → E → ℝ) (t : ℂ) (x : E) := d v (fun s => F s x) t

theorem smooth_partial {k : ℕ∞ω} (h : ContDiff ℝ (k+1) F.uncurry) :
    ContDiff ℝ k (fun p : ℂ × E => fderiv ℝ (fun t => F t p.2) p.1) := by
  let G := fun p : ℂ × E => fun t => F t p.2
  have hG : ContDiff ℝ (k+1) G.uncurry :=
    h.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  exact hG.fderiv contDiff_fst le_rfl

theorem smooth_along {k : ℕ∞ω} (v : ℂ) (h : ContDiff ℝ (k+1) F.uncurry) :
    ContDiff ℝ k (along v F).uncurry :=
  (smooth_partial (k := k) h).clm_apply contDiff_const

theorem smooth_slice (h : ContDiff ℝ 2 F.uncurry) (x : E) :
    ContDiffAt ℝ 2 (fun t => F t x) 0 :=
  (h.comp (contDiff_id.prodMk contDiff_const)).contDiffAt

theorem levi_slice (h : ContDiff ℝ 2 F.uncurry) :
    Continuous (fun x => leviT (fun t => F t x) 0) := by
  have hd (v : ℂ) : Continuous (fun x => along v (along v F) 0 x) :=
    (smooth_along (k := 0) v (smooth_along (k := 1) v h)).continuous.comp (continuous_const.prodMk continuous_id)
  simp_rw [fun x => levi (jet (smooth_slice h x) 1) (jet (smooth_slice h x) Complex.I)]
  exact ((hd 1).add (hd Complex.I)).div_const 4

variable [MeasurableSpace E] [BorelSpace E] {K : Set E} {μ : Measure E} [IsFiniteMeasure μ]

theorem int_d (h : ContDiff ℝ 1 F.uncurry) (hk : IsCompact K) (v t : ℂ) :
    d v (fun s => ∫ x in K, F s x ∂μ) t = ∫ x in K, along v F t x ∂μ := by
  have he := hasFDerivAt_integral_of_contDiffOn (x₀ := t) (f := F)
    univ_mem hk (measure_ne_top μ K) Subset.rfl h.contDiffOn
  have hc : Continuous (fun x => fderiv ℝ (fun s => F s x) t) :=
    (smooth_partial (k := 0) h).continuous.comp (continuous_const.prodMk continuous_id)
  rw [d,he.fderiv,ContinuousLinearMap.integral_apply (hc.continuousOn.integrableOn_compact hk)]
  rfl

theorem int_smooth (h : ContDiff ℝ 2 F.uncurry) (hk : IsCompact K) :
    ContDiffAt ℝ 2 (fun s => ∫ x in K, F s x ∂μ) 0 := by
  have hi : ContDiff ℝ 2 (fun s => ∫ x in K, F s x ∂μ) :=
    ContDiff.parametric_integral (f := F) (n := 2) hk Subset.rfl (measure_ne_top μ K) h
  exact hi.contDiffAt

theorem int_levi (h : ContDiff ℝ 2 F.uncurry) (hk : IsCompact K) :
    leviT (fun s => ∫ x in K, F s x ∂μ) 0 = ∫ x in K, leviT (fun t => F t x) 0 ∂μ := by
  have he (v : ℂ) :
      d v (d v (fun s => ∫ x in K, F s x ∂μ)) 0 =
      ∫ x in K, along v (along v F) 0 x ∂μ := by
    rw [funext (int_d (μ := μ) (h.of_le (by norm_num)) hk v),int_d (smooth_along (k := 1) v h) hk v]
  have hi (v : ℂ) : IntegrableOn (fun x => along v (along v F) 0 x) K μ := by
    have hc : Continuous (fun x => along v (along v F) 0 x) :=
      (smooth_along (k := 0) v (smooth_along (k := 1) v h)).continuous.comp (continuous_const.prodMk continuous_id)
    exact hc.continuousOn.integrableOn_compact hk
  have h₀ := int_smooth (μ := μ) h hk
  rw [levi (jet h₀ 1) (jet h₀ Complex.I),he,he,← integral_add (hi 1) (hi Complex.I),
    ← integral_div]
  exact integral_congr_ae (Eventually.of_forall (fun x =>
    (levi (jet (smooth_slice h x) 1) (jet (smooth_slice h x) Complex.I)).symm))

theorem compactVariation (h : ContDiff ℝ 2 F.uncurry) {χ : Coord n → E}
    (hχ : Continuous χ) {K : Set (Coord n)} (hk : IsCompact K) :
    ContDiffAt ℝ 2 (fun t => ∫ x in K, F t (χ x)) 0 ∧
    leviT (fun t => ∫ x in K, F t (χ x)) 0 = ∫ x in K, leviT (fun t => F t (χ x)) 0 := by
  let μ : Measure E := (volume.restrict K).map χ
  let L := χ '' K
  have hl : IsCompact L := hk.image hχ
  let : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure ((volume.restrict K).map χ))
  have hm : μ.restrict L = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply (ae_map_iff hχ.aemeasurable hl.measurableSet).mpr
    exact (ae_restrict_mem hk.measurableSet).mono fun x hx => mem_image_of_mem χ hx
  have he (f : E → ℝ) (hf : Continuous f) :
      (∫ x in K, f (χ x)) = ∫ y in L, f y ∂μ := by
    rw [hm]
    exact (integral_map hχ.aemeasurable hf.aestronglyMeasurable).symm
  have eq : (fun t => ∫ x in K, F t (χ x)) = fun t => ∫ y in L, F t y ∂μ :=
    funext (fun t => he (F t) (h.continuous.comp (continuous_const.prodMk continuous_id)))
  rw [eq,he _ (levi_slice h)]
  exact ⟨int_smooth h hl,int_levi h hl⟩

end Plane


namespace Plane
open Complex

def polynomial (m a b h : ℝ) (t : ℂ) :=
  m + t.re * a + t.im * b + (t.re*t.re+t.im*t.im) * h

theorem polynomial_jet (v : ℂ) (m a b h : ℝ) :
    Jet v (polynomial m a b h) (a*v.re+b*v.im) (2 * (v.re*v.re+v.im*v.im) * h) := by
  have x := linear v Complex.reCLM
  have y := linear v Complex.imCLM
  have p := (((con v m).add (x.mul (con v a))).add (y.mul (con v b))).add
    (((x.mul x).add (y.mul y)).mul (con v h))
  simp only [Complex.reCLM_apply,Complex.imCLM_apply,Complex.zero_re,Complex.zero_im] at p
  unfold polynomial
  convert p using 1 <;> ring

theorem polynomial_eq (F H t : ℂ) :
    ‖F + t * H‖^2 = polynomial (‖F‖^2)
    (‖F + (1:ℂ) * H‖^2 - ‖F‖^2 - ‖H‖^2)
    (‖F + I * H‖^2 - ‖F‖^2 - ‖H‖^2) (‖H‖^2) t := by
  simp [polynomial,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

theorem constant_mass {μ : Measure (Coord n)} {f H : Coord n → ℂ}
    (hf : MemLp f 2 μ) (hH : MemLp H 2 μ) :
    ContDiffAt ℝ 2 (fun t => ∫ x, ‖f x + t * H x‖^2 ∂μ) 0 ∧
    leviT (fun t => ∫ x, ‖f x + t * H x‖^2 ∂μ) 0 = ∫ x, ‖H x‖^2 ∂μ := by
  let F x := ‖f x‖^2
  let G x := ‖H x‖^2
  let R (s : ℂ) x := ‖f x + s * H x‖^2
  let A s x := R s x - F x - G x
  have hi : Integrable F μ := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hj : Integrable G μ := (memLp_two_iff_integrable_sq_norm hH.aestronglyMeasurable).mp hH
  have ha (s : ℂ) : Integrable (A s) μ := by
    have hl := hf.add (hH.const_smul s)
    have hr : Integrable (R s) μ := (memLp_two_iff_integrable_sq_norm hl.aestronglyMeasurable).mp hl
    exact (hr.sub hi).sub hj
  let m := ∫ x, F x ∂μ
  let a := ∫ x, A 1 x ∂μ
  let b := ∫ x, A I x ∂μ
  let h := ∫ x, G x ∂μ
  have he : (fun t => ∫ x, ‖f x + t * H x‖^2 ∂μ) = polynomial m a b h := by
    funext t
    have ht : (fun x => ‖f x + t * H x‖^2) = fun x =>
        F x + t.re * A 1 x + t.im * A I x + (t.re*t.re+t.im*t.im) * G x :=
      funext fun x => polynomial_eq (f x) (H x) t
    have hx := (ha 1).const_mul t.re
    have hy := (ha I).const_mul t.im
    have hx' : Integrable (fun x => F x + t.re * A 1 x) μ := hi.add hx
    have hy' : Integrable (fun x => F x + t.re * A 1 x + t.im * A I x) μ := hx'.add hy
    rw [ht,integral_add hy' (hj.const_mul _),integral_add hx' hy,
      integral_add hi hx,integral_const_mul,integral_const_mul,integral_const_mul]
    rfl
  have hr := polynomial_jet 1 m a b h
  have hs := polynomial_jet I m a b h
  rw [he,levi hr hs]
  refine ⟨hr.smooth,?_⟩
  change _ = h
  simp
  ring

theorem patch_integral {K : Set (Coord n)} (hk : IsCompact K) {f g : Coord n → ℝ}
    (hf : Integrable f) (hg : IntegrableOn g K)
    (he : ∀ x ∉ K, g x = f x) :
    (∫ x, g x) = (∫ x, f x) + (∫ x in K, g x - f x) := by
  have h : Integrable (K.indicator (fun x => g x - f x)) :=
    (integrable_indicator_iff hk.measurableSet).mpr (hg.sub hf.integrableOn)
  rw [← integral_indicator hk.measurableSet,← integral_add hf h]
  apply integral_congr_ae
  refine Eventually.of_forall (fun x => ?_)
  dsimp only
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    ring
  · rw [indicator_of_notMem hx,add_zero,he x hx]

end Plane


namespace Plane

def density (φ : ℂ → Coord n → ℝ) (t : ℂ) (x : Coord n × ℂ × ℂ) :=
  ‖x.2.1 + t * x.2.2‖^2 * weight (φ t) x.1

theorem smooth_density {φ : ℂ → Coord n → ℝ} (hφ : ContDiff ℝ 2 φ.uncurry) :
    ContDiff ℝ 2 (density φ).uncurry := by
  have hu : ContDiff ℝ 2 (fun p : ℂ × (Coord n × ℂ × ℂ) =>
      p.2.2.1 + p.1 * p.2.2.2) := by fun_prop
  have hr := Complex.reCLM.contDiff.comp hu
  have hi := Complex.imCLM.contDiff.comp hu
  have he : ContDiff ℝ 2 (fun p : ℂ × (Coord n × ℂ × ℂ) => weight (φ p.1) p.2.1) :=
    (hφ.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).neg.exp
  change ContDiff ℝ 2 (fun p : ℂ × (Coord n × ℂ × ℂ) =>
    ‖p.2.2.1 + p.1 * p.2.2.2‖^2 * weight (φ p.1) p.2.1)
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  exact ((hr.mul hr).add (hi.mul hi)).mul he

theorem base_integrable {φ : Coord n → ℝ} (hφ : Continuous φ) {u : Coord n → ℂ}
    (hu : MemLp u 2 (wVol φ)) : Integrable (fun x => ‖u x‖^2 * weight φ x) := by
  have h : Continuous (weight φ) := Real.continuous_exp.comp hφ.neg
  have hi := (integrable_withDensity_iff h.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp
      ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu)
  simpa only [ENNReal.toReal_ofReal (weight_pos φ _).le] using hi

theorem affine_base (F H : ℂ) (r : ℝ) :
    leviT (fun t => ‖F + t * H‖^2 * Real.exp (-r)) 0 = ‖H‖^2 * Real.exp (-r) := by
  have hz : leviT (fun _ => r) 0 = 0 := by rw [levi (con 1 r) (con Complex.I r)]; simp
  rw [affine_exp (u := fun _ => r) contDiffAt_const,hz]
  simp [dt]

theorem levi_congr {f g : ℂ → ℝ} (he : f =ᶠ[𝓝 (0 : ℂ)] g) : leviT f 0 = leviT g 0 := by
  rw [leviT,leviT,he.fderiv.fderiv_eq]


theorem compact_perturbation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {F G : ℂ → E → ℝ}
    (hF : ContDiff ℝ 2 F.uncurry) (hG : ContDiff ℝ 2 G.uncurry)
    {χ : Coord n → E} (hχ : Continuous χ) {K : Set (Coord n)} (hk : IsCompact K)
    (hc : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x ∉ K, F t (χ x) = G t (χ x))
    (hi : ∀ t, Integrable (fun x => G t (χ x)))
    (hl : Integrable (fun x => leviT (fun t => G t (χ x)) 0))
    (hd : ContDiffAt ℝ 2 (fun t => ∫ x, G t (χ x)) 0)
    (he : leviT (fun t => ∫ x, G t (χ x)) 0 = ∫ x, leviT (fun t => G t (χ x)) 0) :
    ContDiffAt ℝ 2 (fun t => ∫ x, F t (χ x)) 0 ∧
    leviT (fun t => ∫ x, F t (χ x)) 0 = ∫ x, leviT (fun t => F t (χ x)) 0 := by
  obtain ⟨ha,hda⟩ := compactVariation hF hχ hk
  obtain ⟨hb,hdb⟩ := compactVariation hG hχ hk
  have hj (t : ℂ) : IntegrableOn (fun x => F t (χ x)) K := by
    have hu : Continuous (fun x => F t (χ x)) :=
      hF.continuous.comp ((continuous_const (y := t)).prodMk hχ)
    exact hu.continuousOn.integrableOn_compact hk
  have h₀ : (fun t => ∫ x, F t (χ x)) =ᶠ[𝓝 (0 : ℂ)]
      fun t => (∫ x, G t (χ x)) +
        ((∫ x in K, F t (χ x)) - (∫ x in K, G t (χ x))) := by
    filter_upwards [hc] with t ht
    rw [← integral_sub (hj t) (hi t).integrableOn]
    exact patch_integral hk (hi t) (hj t) ht
  refine ⟨(hd.add (ha.sub hb)).congr_of_eventuallyEq h₀,?_⟩
  rw [levi_congr h₀,levi_add hd (ha.sub hb),levi_sub ha hb,he,hda,hdb]
  have hj' : IntegrableOn (fun x => leviT (fun t => F t (χ x)) 0) K :=
    ((levi_slice hF).comp hχ).continuousOn.integrableOn_compact hk
  rw [← integral_sub hj' hl.integrableOn]
  exact (patch_integral hk hl hj' (fun x hx => levi_congr
    (hc.mono fun _ h => h x hx))).symm

end Plane

open Plane

/-- Local second variation of the weighted mass. Outside the fixed compact
set the integrand is a quadratic polynomial in the parameter with integrable
coefficients. On the compact set the parameter derivatives pass through the
integral on the compact graph of the two continuous functions. -/
theorem smoothMassVariation {φ : ℂ → Coord n → ℝ} {f H : Coord n → ℂ}
    (hφ : ContDiff ℝ 2 φ.uncurry) {K : Set (Coord n)} (hk : IsCompact K)
    (hc : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x ∉ K, φ t x = φ 0 x)
    (hf : Continuous f) (hH : Continuous H)
    (lf : MemLp f 2 (wVol (φ 0))) (lH : MemLp H 2 (wVol (φ 0))) :
    ContDiffAt ℝ 2 (fun t => mass (φ t) (fun w => f w + t * H w)) 0 ∧
    leviT (fun t => mass (φ t) (fun w => f w + t * H w)) 0 =
      ∫ w, ‖H w - dt (fun s => φ s w) 0 * f w‖^2 -
        leviT (fun s => φ s w) 0 * ‖f w‖^2 ∂wVol (φ 0) := by
  let χ x := (x,f x,H x)
  have hχ : Continuous χ := continuous_id.prodMk (hf.prodMk hH)
  let ψ (_ : ℂ) := φ 0
  have hψ : ContDiff ℝ 2 ψ.uncurry := hφ.comp ((contDiff_const (c := (0 : ℂ))).prodMk contDiff_snd)
  have hp (t : ℂ) : Continuous (φ t) :=
    hφ.continuous.comp ((continuous_const (y := t)).prodMk continuous_id)
  have h₁ : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x ∉ K, density φ t (χ x) = density ψ t (χ x) := by
    filter_upwards [hc] with t ht
    intro x hx
    simp only [density,weight,χ,ψ,ht x hx]
  have h₂ (t : ℂ) : Integrable (fun x => density ψ t (χ x)) :=
    base_integrable (hp 0) (lf.add (lH.const_smul t))
  have h₃ : (fun x => leviT (fun t => density ψ t (χ x)) 0) =
      (fun x => ‖H x‖^2 * weight (φ 0) x) :=
    funext fun x => affine_base (f x) (H x) (φ 0 x)
  have h₄ : (fun t => ∫ x, density ψ t (χ x)) =
      (fun t => ∫ x, ‖f x + t * H x‖^2 ∂wVol (φ 0)) :=
    funext fun t => (wVol_integral (hp 0) _).symm
  have h₅ : (fun t => mass (φ t) (fun w => f w + t * H w)) =
      (fun t => ∫ x, density φ t (χ x)) :=
    funext fun t => mass_density (hp t) _
  obtain ⟨h₆,h₇⟩ := constant_mass lf lH
  have h₈ := compact_perturbation (smooth_density hφ) (smooth_density hψ) hχ hk h₁ h₂
    (by rw [h₃]; exact base_integrable (hp 0) lH) (by rwa [h₄])
    (by rw [h₄,h₃,h₇,wVol_integral (hp 0)])
  rw [h₅,h₈.2,wVol_integral (hp 0)]
  refine ⟨h₈.1,integral_congr_ae (Eventually.of_forall (fun x => ?_))⟩
  exact affine_exp (smooth_slice hφ x) (f x) (H x)


namespace Plane

/-- A common C² cylinder is obtained by compactness. The cutoff is in the parameter only. -/
theorem extend_parameter {φ : ℂ → Coord n → ℝ}
    (hφ : ∀ x, ContDiffAt ℝ ∞ φ.uncurry (0,x)) {K : Set (Coord n)} (hk : IsCompact K)
    (hc : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x ∉ K, φ t x = φ 0 x) :
    ∃ ψ : ℂ → Coord n → ℝ, ContDiff ℝ 2 ψ.uncurry ∧ ψ =ᶠ[𝓝 (0 : ℂ)] φ := by
  let R := {p : ℂ × Coord n | ContDiffAt ℝ 2 φ.uncurry p}
  have hopen : IsOpen R := isOpen_iff_mem_nhds.mpr (by
    intro p hp
    exact (show ContDiffAt ℝ 2 φ.uncurry p from hp).eventually (by simp))
  have hsub : ({0} : Set ℂ) ×ˢ K ⊆ R := by
    rintro ⟨s,x⟩ ⟨hs,_⟩
    change s = 0 at hs
    subst s
    change ContDiffAt ℝ 2 φ.uncurry (0,x)
    exact (hφ x).of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  obtain ⟨U,V,hU,_,hu,hv,hUV⟩ := generalized_tube_lemma isCompact_singleton hk hopen hsub
  obtain ⟨T,hT,hTo,ht⟩ := mem_nhds_iff.mp hc
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ((hU.inter hTo).mem_nhds
    (show (0 : ℂ) ∈ U ∩ T from ⟨hu (mem_singleton _),ht⟩))
  have hs {t : ℂ} (ht : t ∈ Metric.ball 0 r) (x : Coord n) :
      ContDiffAt ℝ 2 φ.uncurry (t,x) := by
    by_cases hx : x ∈ K
    · exact hUV ⟨(hr' ht).1,hv hx⟩
    · have h₀ : ContDiffAt ℝ 2 (fun p : ℂ × Coord n => φ 0 p.2) (t,x) :=
        ContDiffAt.comp (f := fun p : ℂ × Coord n => ((0 : ℂ),p.2)) (g := φ.uncurry) (t,x)
          ((hφ x).of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)) (contDiffAt_const.prodMk contDiffAt_snd)
      refine h₀.congr_of_eventuallyEq ?_
      have hn : T ×ˢ Kᶜ ∈ 𝓝 (t,x) := (hTo.prod hk.isClosed.isOpen_compl).mem_nhds
        ⟨(hr' ht).2,hx⟩
      filter_upwards [hn] with p hp using hT hp.1 p.2 hp.2
  let b : ContDiffBump (0 : ℂ) := ⟨r/4,r/2,by linarith,by linarith⟩
  let ψ := fun (t : ℂ) (x : Coord n) => b t * φ t x
  refine ⟨ψ,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · rintro ⟨t,x⟩
    by_cases ht : t ∈ Metric.ball 0 r
    · exact ((((show ContDiff ℝ ∞ b from b.contDiff).of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp) : ContDiff ℝ 2 b).comp
        (contDiff_fst (E := ℂ) (F := Coord n))).contDiffAt).mul (hs ht x)
    · have hlt : b.rOut < dist t 0 :=
        (show r/2 < r from by linarith).trans_le (not_lt.mp ht)
      have hn : ∀ᶠ p : ℂ × Coord n in 𝓝 (t,x), b.rOut < dist p.1 0 :=
        (continuous_fst.dist continuous_const).continuousAt.eventually (lt_mem_nhds hlt)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hn] with p hp
      simp [Function.uncurry,ψ,b.zero_of_le_dist hp.le]
  · filter_upwards [b.eventuallyEq_one] with t ht
    funext x
    change b t = 1 at ht
    simp [ψ,ht]

theorem continuous_weight_mem {φ ψ : Coord n → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {K : Set (Coord n)} (hk : IsCompact K) (he : ∀ x ∉ K, ψ x = φ x)
    {f : Coord n → ℂ} (hf : Continuous f) (lf : MemLp f 2 (wVol φ)) :
    MemLp f 2 (wVol ψ) := by
  refine (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr ?_
  have h : Continuous (weight ψ) := Real.continuous_exp.comp hψ.neg
  apply (integrable_withDensity_iff h.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
  simp only [ENNReal.toReal_ofReal (weight_pos ψ _).le]
  let a x := ‖f x‖^2 * weight φ x
  let g x := ‖f x‖^2 * weight ψ x
  have ha : Integrable a := base_integrable hφ lf
  have hg : IntegrableOn g K := ((hf.norm.pow 2).mul h).continuousOn.integrableOn_compact hk
  have hi : Integrable (K.indicator (fun x => g x - a x)) :=
    (integrable_indicator_iff hk.measurableSet).mpr (hg.sub ha.integrableOn)
  refine (ha.add hi).congr (Eventually.of_forall (fun x => ?_))
  change a x + K.indicator (fun z => g z - a z) x = g x
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    ring
  · rw [indicator_of_notMem hx,add_zero]
    simp only [a,g,weight,he x hx]

end Plane

open Plane

variable {φ : ℂ → Coord n → ℝ} {f H : Coord n → ℂ}

theorem massMemLp (hφ : ∀ x, ContDiffAt ℝ ∞ φ.uncurry (0,x))
    {K : Set (Coord n)} (hk : IsCompact K)
    (hc : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x ∉ K, φ t x = φ 0 x)
    (hf : Continuous f) (hH : Continuous H)
    (lf : MemLp f 2 (wVol (φ 0))) (lH : MemLp H 2 (wVol (φ 0))) :
    ∀ᶠ t in 𝓝 (0 : ℂ), MemLp (fun x => f x + t * H x) 2 (wVol (φ t)) := by
  obtain ⟨ψ,hψ,he⟩ := extend_parameter hφ hk hc
  have hp (t : ℂ) : Continuous (ψ t) := hψ.continuous.comp (continuous_const.prodMk continuous_id)
  filter_upwards [hc,he] with t ht hte
  exact continuous_weight_mem (he.eq_of_nhds ▸ hp 0) (hte ▸ hp t) hk ht
    (hf.add (continuous_const.mul hH)) (lf.add (lH.const_smul t))

/-- Second variation under a weight which is smooth along the central slice. -/
theorem massVariation (hφ : ∀ x, ContDiffAt ℝ ∞ φ.uncurry (0,x))
    {K : Set (Coord n)} (hk : IsCompact K)
    (hc : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x ∉ K, φ t x = φ 0 x)
    (hf : Continuous f) (hH : Continuous H)
    (lf : MemLp f 2 (wVol (φ 0))) (lH : MemLp H 2 (wVol (φ 0))) :
    ContDiffAt ℝ 2 (fun t => mass (φ t) (fun w => f w + t * H w)) 0 ∧
    leviT (fun t => mass (φ t) (fun w => f w + t * H w)) 0 =
      ∫ w, ‖H w - dt (fun s => φ s w) 0 * f w‖^2 -
        leviT (fun s => φ s w) 0 * ‖f w‖^2 ∂wVol (φ 0) := by
  obtain ⟨ψ,hψ,he⟩ := extend_parameter hφ hk hc
  have hb : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x ∉ K, ψ t x = ψ 0 x := by
    filter_upwards [hc,he] with t ht hte
    rwa [hte,he.eq_of_nhds]
  obtain ⟨hs,hl⟩ := smoothMassVariation hψ hk hb hf hH (by rwa [he.eq_of_nhds])
    (by rwa [he.eq_of_nhds])
  have hi : (fun t => mass (φ t) (fun w => f w + t * H w)) =ᶠ[𝓝 (0 : ℂ)]
      fun t => mass (ψ t) (fun w => f w + t * H w) := by
    filter_upwards [he] with t ht
    rw [ht]
  refine ⟨hs.congr_of_eventuallyEq hi,?_⟩
  rw [levi_congr hi,hl,he.eq_of_nhds]
  apply integral_congr_ae
  refine Eventually.of_forall (fun x => ?_)
  have hx : (fun t => ψ t x) =ᶠ[𝓝 (0 : ℂ)] fun t => φ t x := he.mono fun t h => congrFun h x
  dsimp only
  rw [levi_congr hx,dt,dt,hx.fderiv_eq]

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end

