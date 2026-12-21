import Mathlib.Analysis.Complex.HasPrimitives
import NonlinearBKNMorphism.Analysis.Vanishing.ScalarEnergy
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexRegularity
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.RealComplexDerivative

/-! # Holomorphic limits of asymptotically holomorphic functions -/

noncomputable section

open Complex Set Filter MeasureTheory Metric
open scoped Topology ContDiff Interval Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.MultiComplexRegularity

namespace NonlinearBKNMorphism.ProjectiveMonodromy

set_option maxHeartbeats 1000000

private theorem limit_zero {l : Filter ℕ} {a : ℕ → ℂ} (C : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ‖a n‖ ≤ ε * C) :
    Tendsto a l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hpos : 0 < |C| + 1 := by positivity
  let ε := δ / (|C| + 1)
  have he : 0 < ε := div_pos hδ hpos
  have hsmall : ε * C < δ :=
    calc
    _ < ε * (|C| + 1) := mul_lt_mul_of_pos_left (by linarith [le_abs_self C]) he
    _ = δ := div_mul_cancel₀ _ hpos.ne'
  filter_upwards [h ε he] with n hn
  exact (dist_zero_right _).trans_lt (hn.trans_lt hsmall)

private theorem edge_limit {l : Filter ℕ} {a b : ℝ} {K : Set ℂ} {g : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (h : TendstoUniformlyOn g f l K)
    (hg : ∀ n, ContinuousOn (g n) K) (hf : ContinuousOn f K)
    (c : ℝ → ℂ) (hc : Continuous c) (hm : MapsTo c [[a,b]] K) :
    Tendsto (fun n => ∫ t in a..b, g n (c t)) l (𝓝 (∫ t in a..b, f (c t))) := by
  apply tendsto_sub_nhds_zero_iff.mp
  apply limit_zero |b - a|
  intro ε hε
  filter_upwards [h _ (Metric.dist_mem_uniformity hε)] with n hn
  have i₁ : IntervalIntegrable (fun t => g n (c t)) volume a b :=
    ((hg n).comp hc.continuousOn hm).intervalIntegrable
  have i₂ : IntervalIntegrable (fun t => f (c t)) volume a b :=
    (hf.comp hc.continuousOn hm).intervalIntegrable
  rw [← intervalIntegral.integral_sub i₁ i₂]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have hx : dist (f (c t)) (g n (c t)) < ε := hn _ (hm (uIoc_subset_uIcc ht))
  rw [dist_comm, dist_eq_norm] at hx
  exact hx.le

private theorem wedge_limit {l : Filter ℕ} {z w : ℂ} {g : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (h : TendstoUniformlyOn g f l (Rectangle z w))
    (hg : ∀ n, ContinuousOn (g n) (Rectangle z w)) (hf : ContinuousOn f (Rectangle z w)) :
    Tendsto (fun n => wedgeIntegral z w (g n)) l (𝓝 (wedgeIntegral z w f)) := by
  apply Tendsto.add
  · exact edge_limit h hg hf (fun x => (x : ℂ) + z.im * I) (by fun_prop)
      (fun x hx => by simp [Rectangle, mem_reProdIm, hx])
  · apply Tendsto.const_smul
    exact edge_limit h hg hf (fun y => (w.re : ℂ) + y * I) (by fun_prop)
      (fun y hy => by simp [Rectangle, mem_reProdIm, hy])

set_option maxHeartbeats 140000 in
private theorem integrable_of_cont {z w : ℂ} {F : ℂ → ℂ}
    (hc : ContinuousOn F (Rectangle z w)) : IntegrableOn F (Rectangle z w) :=
  hc.integrableOn_compact (isCompact_uIcc.reProdIm isCompact_uIcc)

set_option maxHeartbeats 140000 in
private theorem cr_continuous {f : ℂ → ℂ} {u : ℂ} (hd : ContDiffAt ℝ 1 f u) :
    ContinuousAt (fun x => I * fderiv ℝ f x 1 - fderiv ℝ f x I) u := by
  have hc : ContinuousAt (fderiv ℝ f) u := hd.continuousAt_fderiv one_ne_zero
  exact (continuousAt_const.mul (hc.clm_apply continuousAt_const)).sub
    (hc.clm_apply continuousAt_const)

set_option maxHeartbeats 140000 in
private theorem rectangle_integrable {z w : ℂ} {f : ℂ → ℂ}
    (hd : ∀ x ∈ Rectangle z w, ContDiffAt ℝ 1 f x) :
    IntegrableOn (fun u => I • fderiv ℝ f u 1 - fderiv ℝ f u I) (Rectangle z w) := by
  simp only [smul_eq_mul]
  exact integrable_of_cont (fun u hu => (cr_continuous (hd u hu)).continuousWithinAt)

set_option maxHeartbeats 140000 in
private theorem double_norm {z w : ℂ} {F : ℂ → ℂ} {ε : ℝ}
    (hb : ∀ x ∈ Rectangle z w, dist 0 (F x) < ε) :
    ‖∫ x in z.re..w.re, ∫ y in z.im..w.im, F ((x : ℂ) + y * I)‖ ≤
      ε * |w.im-z.im| * |w.re-z.re| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  have hs := hb ((x : ℂ) + y * I)
    (by simp [Rectangle, mem_reProdIm, uIoc_subset_uIcc hx, uIoc_subset_uIcc hy])
  rw [dist_zero_left] at hs
  exact hs.le

set_option maxHeartbeats 140000 in
private theorem wedge_norm {z w : ℂ} {f : ℂ → ℂ} {ε : ℝ}
    (hd : ∀ x ∈ Rectangle z w, ContDiffAt ℝ 1 f x)
    (hb : ∀ x ∈ Rectangle z w, dist 0 (I • fderiv ℝ f x 1 - fderiv ℝ f x I) < ε) :
    ‖wedgeIntegral z w f + wedgeIntegral w z f‖ ≤ ε * (|w.im-z.im| * |w.re-z.re|) := by
  have hdn : DifferentiableOn ℝ f (Rectangle z w) := fun u hu =>
    ((hd u hu).differentiableAt one_ne_zero).differentiableWithinAt
  have hi := rectangle_integrable hd
  rw [wedgeIntegral_add_wedgeIntegral_eq,
      integral_boundary_rect_of_differentiableOn_real f z w hdn hi, ← mul_assoc]
  exact double_norm (F := fun u => I • fderiv ℝ f u 1 - fderiv ℝ f u I) hb

/-- The Cauchy–Riemann defects control the integrals on rectangles, so the limit
is conservative and hence holomorphic by Morera's theorem. -/
private theorem rectangle_limit {l : Filter ℕ} [l.NeBot] {U : Set ℂ} {g : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (ho : IsOpen U) (hd : ∀ n x, x ∈ U → ContDiffAt ℝ 1 (g n) x)
    (hg : TendstoLocallyUniformlyOn g f l U)
    (hb : TendstoLocallyUniformlyOn
      (fun n z => I • fderiv ℝ (g n) z 1 - fderiv ℝ (g n) z I) 0 l U) :
    DifferentiableOn ℂ f U := by
  have hc (n) : ContinuousOn (g n) U := fun z hz =>
    (hd n z hz).continuousAt.continuousWithinAt
  have hf := hg.continuousOn (Eventually.of_forall hc).frequently
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn ho).mp ⟨?_, hf⟩
  intro z w hzw
  rw [← add_eq_zero_iff_eq_neg]
  have hw (a b : ℂ) (hab : Rectangle a b ⊆ U) :=
    wedge_limit (z := a) (w := b)
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_uIcc.reProdIm isCompact_uIcc)).mp (hg.mono hab))
      (fun n => (hc n).mono hab) (hf.mono hab)
  have hwz : Rectangle w z ⊆ U := by simpa [Rectangle, uIcc_comm] using hzw
  refine tendsto_nhds_unique ((hw z w hzw).add (hw w z hwz)) ?_
  apply limit_zero (|w.im - z.im| * |w.re - z.re|)
  intro ε hε
  have hK : IsCompact (Rectangle z w) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hbar := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (hb.mono hzw)
  filter_upwards [hbar _ (Metric.dist_mem_uniformity hε)] with n hn
  exact wedge_norm (fun u hu => hd n u (hzw hu)) hn

variable {E : Type*} [NormedAddCommGroup E]

/-- Radial convolution reproduces continuous functions holomorphic on every
affine line, since only one-dimensional averages enter the formula. -/
private theorem line_smooth_inner [InnerProductSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : Set E} {f : E → ℂ} (ho : IsOpen U) (hc : ContinuousOn f U)
    (hl : ∀ x v : E, DifferentiableOn ℂ (fun z : ℂ => f (x + z • v))
      ((fun z : ℂ => x + z • v) ⁻¹' U)) : ContDiffOn ℝ ∞ f U := by
  intro x hx
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp ho x hx
  let r := ε / 8
  have hr : 0 < r := by dsimp [r]; positivity
  have houter : closedBall x (2*(2*r)) ⊆ U :=
    (closedBall_subset_ball (by dsimp [r]; linarith : 2*(2*r) < ε)).trans hεU
  obtain ⟨g, hg, _, heq⟩ := exists_compact_cutoff ho f hc x
    (by linarith : 0 < 2*r) houter
  obtain ⟨κ, hκ, hκc, hκs, hκr, hκu⟩ := exists_radial_kernel (E := E) volume hr
  let u : E → ℂ := κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  let : (volume : Measure E).IsNegInvariant :=
    ⟨(LinearIsometryEquiv.neg ℝ (E := E)).measurePreserving.map_eq⟩
  have smooth : ContDiff ℝ ∞ u := hκc.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) hκ hg.locallyIntegrable
  apply ContDiffAt.contDiffWithinAt
  apply smooth.contDiffAt.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr : x ∈ ball x r)] with y hy
  have hy' : dist y x < r := hy
  have gy : g y = f y := heq (by change dist y x ≤ 2*r; linarith)
  rw [← gy]
  symm
  apply radial_reproduce κ g y hκ.continuous hκc hκr hκu hg
  intro w hw
  have hw' : ‖w‖ < r := mem_ball_zero_iff.mp (hκs hw)
  have disk (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) :
      y + z • (-w) ∈ closedBall x (2*r) := by
    change dist (y + z • (-w)) x ≤ 2*r
    refine (dist_triangle _ y x).trans ?_
    rw [dist_eq_norm (y + z • (-w)) y, add_sub_cancel_left, norm_smul, norm_neg]
    have := mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hz) (norm_nonneg w)
    linarith
  have hdisk : DifferentiableOn ℂ (fun z : ℂ => g (y + z • (-w))) (closedBall 0 1) := by
    refine ((hl y (-w)).mono ?_).congr (fun z hz => heq (disk z hz))
    exact fun z hz => houter
      (closedBall_subset_closedBall (by linarith : 2*r ≤ 2*(2*r)) (disk z hz))
  have mean := MultiComplex.unitCircle_mean _ hdisk
  simpa only [zero_smul, add_zero, sub_zero, smul_neg, ← sub_eq_add_neg,
    RCLike.real_smul_eq_coe_smul (K := ℂ)] using! mean

variable [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

private theorem line_deriv (x v : E) (z : ℂ) :
    HasFDerivAt (fun t : ℂ => x + t • v)
      ((ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ) z := by
  exact ((ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ).hasFDerivAt.const_add x

/-- A continuous function holomorphic on every complex affine line in an
open set of a finite-dimensional complex normed space is holomorphic. -/
theorem differentiableOn_of_lines [FiniteDimensional ℂ E] {U : Set E} {f : E → ℂ}
    (ho : IsOpen U) (hc : ContinuousOn f U)
    (hl : ∀ x v : E, DifferentiableOn ℂ (fun z : ℂ => f (x + z • v))
      ((fun z : ℂ => x + z • v) ⁻¹' U)) : DifferentiableOn ℂ f U := by
  let n := Module.finrank ℂ E
  let e : E ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (LinearEquiv.ofFinrankEq E _ (by simp [n])).toContinuousLinearEquiv
  let V := e.symm ⁻¹' U
  have hV : IsOpen V := ho.preimage e.symm.continuous
  have hg : ContinuousOn (f ∘ e.symm) V :=
    hc.comp e.symm.continuous.continuousOn (fun _ hx => hx)
  have hlg (y w : EuclideanSpace ℂ (Fin n)) :
      DifferentiableOn ℂ (fun z : ℂ => (f ∘ e.symm) (y + z • w))
        ((fun z : ℂ => y + z • w) ⁻¹' V) := by
    simpa only [Function.comp_def, V, preimage_preimage, map_add, map_smul] using
      hl (e.symm y) (e.symm w)
  have hs : ContDiffOn ℝ ∞ f U := by
    let := InnerProductSpace.rclikeToReal ℂ (EuclideanSpace ℂ (Fin n))
    let : MeasurableSpace (EuclideanSpace ℂ (Fin n)) := borel _
    let : BorelSpace (EuclideanSpace ℂ (Fin n)) := ⟨rfl⟩
    have he : ContDiffOn ℝ ∞ (e : E → EuclideanSpace ℂ (Fin n)) U :=
      (e.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffOn
    have hm : Set.MapsTo e U V := fun x hx => by
      simpa only [V, Set.mem_preimage, e.symm_apply_apply] using hx
    simpa only [Function.comp_assoc, e.symm_comp_self, Function.comp_id] using
      (line_smooth_inner hV hg hlg).comp he hm
  intro x hx
  have hr := (hs.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_complex_of_real hr
  intro v
  let c : ℂ → E := fun z => x + z • v
  have cm : c ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
    (line_deriv x v 0).continuousAt.preimage_mem_nhds (ho.mem_nhds (by simpa using hx))
  have hline : DifferentiableAt ℂ (f ∘ c) 0 := (hl x v).differentiableAt cm
  have hr' : DifferentiableAt ℝ f (c 0) := by simpa [c] using hr
  have eq := (hr'.hasFDerivAt.comp 0 (line_deriv x v 0)).unique
    (hline.hasFDerivAt.restrictScalars ℝ)
  have hv := DFunLike.congr_fun eq 1
  have hi := DFunLike.congr_fun eq I
  change fderiv ℝ f (c 0) ((1:ℂ) • v) = fderiv ℂ (f ∘ c) 0 1 at hv
  change fderiv ℝ f (c 0) (I • v) = fderiv ℂ (f ∘ c) 0 I at hi
  have hz : c 0 = x := by simp [c]
  rw [one_smul, hz] at hv
  rw [hz] at hi
  rw [hv, hi, ← map_smul, smul_eq_mul, mul_one]

/-- Locally uniform limits of real C¹ functions with vanishing antiholomorphic
differentials are holomorphic, without any regularity assumption on the limit. -/
theorem holomorphic_limit [FiniteDimensional ℂ E] {l : Filter ℕ} [l.NeBot]
    {U : Set E} {g : ℕ → E → ℂ} {f : E → ℂ}
    (ho : IsOpen U) (hd : ∀ n x, x ∈ U → ContDiffAt ℝ 1 (g n) x)
    (hg : TendstoLocallyUniformlyOn g f l U)
    (hb : TendstoLocallyUniformlyOn
      (fun n x => Vanishing.Scalar.barPart (fderiv ℝ (g n) x)) 0 l U) :
    DifferentiableOn ℂ f U := by
  have hc (n) : ContinuousOn (g n) U := fun x hx =>
    (hd n x hx).continuousAt.continuousWithinAt
  apply differentiableOn_of_lines ho (hg.continuousOn (Eventually.of_forall hc).frequently)
  intro x v
  let c : ℂ → E := fun z => x + z • v
  have cc : Continuous c := by unfold c; fun_prop
  have cm : MapsTo c (c ⁻¹' U) U := fun _ h => h
  have cd : ContDiff ℝ 1 c :=
    contDiff_const.add ((ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ).contDiff
  refine rectangle_limit (ho.preimage cc) (fun n z hz =>
    (hd n (c z) hz).comp z cd.contDiffAt) (hg.comp c cm cc.continuousOn) ?_
  let L : (E →L[ℝ] ℂ) →L[ℝ] ℂ := (2 * I) • ContinuousLinearMap.apply ℝ ℂ v
  have hL := L.uniformContinuous.comp_tendstoLocallyUniformlyOn (hb.comp c cm cc.continuousOn)
  have hz : (L ∘ ((0 : E → E →L[ℝ] ℂ) ∘ c)) = 0 := by ext; simp
  rw [hz] at hL
  apply hL.congr
  intro n z hu
  have he := (((hd n (c z) hu).differentiableAt one_ne_zero).hasFDerivAt.comp z
    (line_deriv x v z)).fderiv
  change fderiv ℝ (g n ∘ c) z = _ at he
  change (2 * I) * Vanishing.Scalar.barPart (fderiv ℝ (g n) (c z)) v =
    I * fderiv ℝ (g n ∘ c) z 1 - fderiv ℝ (g n ∘ c) z I
  rw [he, Vanishing.Scalar.barPart_apply]
  let D := fderiv ℝ (g n) (c z)
  change (2 * I) * ((D v + I * D (I • v)) / 2) =
    I * D ((1:ℂ) • v) - D (I • v)
  rw [one_smul]
  linear_combination (D (I • v)) * I_sq

end NonlinearBKNMorphism.ProjectiveMonodromy
