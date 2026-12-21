import NonlinearBKNMorphism.Geometry.Mabuchi.LaplacianTestAverages
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal Convolution
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {n : ℕ}
private lemma kernel_compact {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (kernel (n := n) r) :=
  HasCompactSupport.of_support_subset_isCompact (region_compact n r)
    (fun _ hx => by by_contra h; exact hx (kernel_support hr h).2)

lemma mean_translate {r : ℝ} (hr : 0 < r) (f : Coord n → ℝ) (z : Coord n) :
    mean r f z 1 = ∫ y, kernel r (y-z) * f y ∂chartLebesgue n := by
  unfold mean
  simp only [one_smul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [(kernel_support hr hx).2,zero_mul])]
  rw [← integral_add_right_eq_self (μ := chartLebesgue n)
    (fun y => kernel r (y-z) * f y) z]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp only [add_comm x z,add_sub_cancel_left]

def smoothMean (r : ℝ) (g : Coord n → ℝ) (z : Coord n) :=
  ∫ y, g y * kernel r (z-y) ∂chartLebesgue n

lemma smoothMean_smooth {r : ℝ} (hr : 0 < r) {g : Coord n → ℝ}
    (hg : Integrable g (chartLebesgue n)) : ContDiff ℝ ∞ (smoothMean r g) :=
  (kernel_compact hr).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hg.locallyIntegrable (kernel_smooth n r)

lemma mean_duality {r : ℝ} (hr : 0 < r) {f g : Coord n → ℝ}
    (hf : Integrable f (chartLebesgue n)) (hg : Integrable g (chartLebesgue n)) :
    (∫ z, g z * mean r f z 1 ∂chartLebesgue n) =
      ∫ z, smoothMean r g z * f z ∂chartLebesgue n := by
  let μ := chartLebesgue n
  let F := fun z y => g z * (kernel r (y-z) * f y)
  obtain ⟨C,hC⟩ := (kernel_compact hr).exists_bound_of_continuousOn (kernel_smooth n r).continuous.continuousOn
  have hbound (x : Coord n) : ‖kernel r x‖ ≤ max C 0 := by
    by_cases hx : x ∈ tsupport (kernel r)
    · exact (hC x hx).trans (le_max_left _ _)
    rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
    exact le_max_right _ _
  have hfg : Integrable F.uncurry (μ.prod μ) := by
    have hk : Continuous (fun p : Coord n × Coord n => kernel r (p.2 - p.1)) :=
      (kernel_smooth n r).continuous.comp (continuous_snd.sub continuous_fst)
    have h0 := (hg.mul_prod hf).norm.const_mul (max C 0)
    apply h0.mono'
    · have hh := (hg.mul_prod hf).aestronglyMeasurable
      apply (hk.aestronglyMeasurable.mul hh).congr
      exact ae_of_all _ (fun ⟨z,y⟩ => mul_left_comm _ _ _)
    · refine ae_of_all _ (fun ⟨z,y⟩ => ?_)
      change ‖g z * (kernel r (y-z) * f y)‖ ≤ max C 0 * ‖g z * f y‖
      rw [norm_mul,norm_mul,norm_mul,mul_left_comm]
      exact mul_le_mul_of_nonneg_right (hbound _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  simp only [mean_translate hr,smoothMean,← integral_const_mul,← integral_mul_const]
  refine (integral_integral_swap (f := F) hfg).trans ?_
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  apply integral_congr_ae
  exact ae_of_all _ fun z => (mul_assoc _ _ _).symm

def dualCorrection (r : ℝ) (g : Coord n → ℝ) (z : Coord n) :=
  correction r (fun y => g (-y)) (-z)

lemma dualCorrection_smooth {g : Coord n → ℝ} (hg : ContDiff ℝ ∞ g) (r : ℝ) :
    ContDiff ℝ ∞ (dualCorrection r g) :=
  (correction_smooth r (hg.comp contDiff_id.neg)).comp contDiff_id.neg

private lemma dual_translate (f g : Coord n → ℝ) (v : Coord n) (s t : ℝ) :
    (∫ z, g z * (s * (t * f (z + v))) ∂chartLebesgue n) =
      ∫ z, f z * (s * (t * g (-(-z + v)))) ∂chartLebesgue n := by
  rw [← integral_add_right_eq_self (μ := chartLebesgue n)
    (fun z => f z * (s * (t * g (-(-z + v))))) v]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have h : -(-(z + v) + v) = z := by abel
  dsimp only
  rw [h]
  ring

private lemma swap_on_compact {P : Type*} [MeasurableSpace P] [TopologicalSpace P]
    [BorelSpace P] [T2Space P] [SecondCountableTopology P]
    {ν : Measure P} [IsFiniteMeasureOnCompacts ν] [SFinite ν]
    {K : Set P} (hk : IsCompact K) {g : Coord n → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (F : Coord n → P → ℝ) (h : Continuous F.uncurry) :
    (∫ z, g z * (∫ y in K, F z y ∂ν) ∂chartLebesgue n) =
      ∫ y in K, (∫ z, g z * F z y ∂chartLebesgue n) ∂ν := by
  let S := tsupport g
  have hs : IsCompact S := hgc
  have hrest (f : Coord n → ℝ) :
      (∫ z in S, g z * f z ∂chartLebesgue n) =
        ∫ z, g z * f z ∂chartLebesgue n := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hz) _
  rw [← hrest (fun z => ∫ y in K, F z y ∂ν)]
  simp_rw [← hrest (fun z => F z _)]
  simp_rw [← integral_const_mul]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact ContinuousOn.integrableOn_compact (hs.prod hk) (((hg.comp continuous_fst).mul h).continuousOn)

private lemma dual_interchange (r : ℝ) {g : Coord n → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (F : Coord n → ℝ → Coord n → ℝ)
    (h : Continuous (fun p : (Coord n × ℝ) × Coord n => F p.1.1 p.1.2 p.2)) :
    (∫ z, g z * (∫ t in Icc (0 : ℝ) 1, ∫ x in region n r, F z t x ∂chartLebesgue n)
      ∂chartLebesgue n) =
      ∫ t in Icc (0 : ℝ) 1, ∫ x in region n r,
        (∫ z, g z * F z t x ∂chartLebesgue n) ∂chartLebesgue n := by
  let A := fun z t => ∫ x in region n r, F z t x ∂chartLebesgue n
  have ha : Continuous A.uncurry :=
    continuous_parametric_integral_of_continuous
      (f := fun p : Coord n × ℝ => fun x => F p.1 p.2 x)
      h (region_compact n r)
  rw [swap_on_compact (ν := volume) isCompact_Icc hg hgc A ha]
  apply integral_congr_ae
  refine ae_of_all _ (fun t => ?_)
  exact swap_on_compact (ν := chartLebesgue n) (region_compact n r) hg hgc
    (fun z x => F z t x) (h.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))

theorem correction_duality (r : ℝ) {f g : Coord n → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    (∫ z, g z * correction r f z ∂chartLebesgue n) =
      ∫ z, f z * dualCorrection r g z ∂chartLebesgue n := by
  let A := fun z t (x : Coord n) => weight r x * (t * f (z + t • x))
  let B := fun z t (x : Coord n) => weight r x * (t * g (-(-z + t • x)))
  have hw := (weight_smooth n r).continuous
  have ha : Continuous (fun p : (Coord n × ℝ) × Coord n => A p.1.1 p.1.2 p.2) :=
    (hw.comp continuous_snd).mul ((continuous_snd.comp continuous_fst).mul
      (hf.comp ((continuous_fst.comp continuous_fst).add
        ((continuous_snd.comp continuous_fst).smul continuous_snd))))
  have hb : Continuous (fun p : (Coord n × ℝ) × Coord n => B p.1.1 p.1.2 p.2) :=
    (hw.comp continuous_snd).mul ((continuous_snd.comp continuous_fst).mul
      (hg.comp (((continuous_fst.comp continuous_fst).neg.add
        ((continuous_snd.comp continuous_fst).smul continuous_snd)).neg)))
  refine (dual_interchange r hg hgc A ha).trans (Eq.trans ?_ (dual_interchange r hf hfc B hb).symm)
  apply integral_congr_ae
  refine ae_of_all _ (fun t => ?_)
  apply integral_congr_ae
  exact ae_of_all _ (fun x => dual_translate f g (t • x) (weight r x) t)

private lemma laplace_vanish {u : Coord n → ℝ} {z : Coord n}
    (h : z ∉ tsupport u) : flatLaplace u z = 0 := by
  have hd (v : Coord n) : direction v u =ᶠ[𝓝 z] 0 := by
    filter_upwards [((notMem_tsupport_iff_eventuallyEq.mp h).fderiv (𝕜 := ℝ))] with y hy
    unfold direction
    rw [hy]
    simp
  apply Finset.sum_eq_zero
  intro i _
  change fderiv ℝ (direction (realFrame n i) u) z (realFrame n i) = _
  rw [(hd _).fderiv_eq]
  simp

private lemma test_mul {F f : Coord n → ℝ} (hF : Integrable F (chartLebesgue n))
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun z => F z * f z) (chartLebesgue n) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
  exact hF.mul_bdd hf.aestronglyMeasurable (ae_of_all _ hC)

lemma regular_on_ball {F H : Coord n → ℝ} {p : Coord n} {b : ℝ} (hb : 0 < b)
    (hF : Integrable F (chartLebesgue n)) (hH : ContDiff ℝ ∞ H) (hc : HasCompactSupport H)
    (hw : ∀ ψ : Coord n → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ closedBall p (b+b) →
      (∫ z, F z * flatLaplace ψ z ∂chartLebesgue n) =
        ∫ z, H z * ψ z ∂chartLebesgue n) :
    ∃ u : Coord n → ℝ, ContDiff ℝ ∞ u ∧
      ∀ᵐ z ∂chartLebesgue n, z ∈ ball p b → F z = u z := by
  obtain ⟨r,hr,_,hm,hform⟩ := test_mean_formula (p := p) hb
  let M := ∫ x, kernel r x ∂chartLebesgue n
  let A := smoothMean r F
  let B := dualCorrection r H
  have ha : ContDiff ℝ ∞ A := smoothMean_smooth hr hF
  have hB : ContDiff ℝ ∞ B := dualCorrection_smooth hH r
  have hdiff : LocallyIntegrable (fun z => M * F z - (A z - B z)) (chartLebesgue n) :=
    (hF.const_mul M).locallyIntegrable.sub (ha.continuous.sub hB.continuous).locallyIntegrable
  have he : ∀ᵐ z ∂chartLebesgue n, z ∈ ball p b → M * F z - (A z - B z) = 0 := by
    apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hdiff.locallyIntegrableOn _)
    intro ψ hψ hs ht
    obtain ⟨hK,hKs,hL⟩ := hform ψ hψ (ht.trans ball_subset_closedBall)
    have hk' : HasCompactSupport (flatLaplace (correction r ψ)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p (b+b)) ?_
      intro z hz
      by_contra hn
      exact hz (laplace_vanish (fun h => hn (hKs h)))
    have hi := test_mul hF hψ.continuous hs
    have hi' := test_mul hF (laplace_smooth hK).continuous hk'
    have hab : Integrable (fun z => A z * ψ z) (chartLebesgue n) :=
      (ha.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hs.mul_left
    have hbb : Integrable (fun z => B z * ψ z) (chartLebesgue n) :=
      (hB.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hs.mul_left
    have hid : (∫ z, A z * ψ z ∂chartLebesgue n) =
        (∫ z, B z * ψ z ∂chartLebesgue n) +
        ∫ z, M * (F z * ψ z) ∂chartLebesgue n := by
      have hswap : (∫ z, B z * ψ z ∂chartLebesgue n) =
          ∫ z, ψ z * dualCorrection r H z ∂chartLebesgue n :=
        integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
      rw [hswap,← mean_duality hr (hψ.continuous.integrable_of_hasCompactSupport hs) hF,
        ← correction_duality r hψ.continuous hs hH.continuous hc,
        ← hw _ hK hKs,← integral_add hi' (hi.const_mul M)]
      apply integral_congr_ae
      refine ae_of_all _ (fun z => ?_)
      dsimp only
      rw [hL z]
      unfold M
      ring
    have hpoint (z : Coord n) :
        ψ z • (M * F z - (A z - B z)) = M * (F z * ψ z) - (A z * ψ z - B z * ψ z) := by
      rw [smul_eq_mul]
      ring
    simp_rw [hpoint]
    have hdiff' : Integrable (fun z => A z * ψ z - B z * ψ z) (chartLebesgue n) := hab.sub hbb
    rw [integral_sub (hi.const_mul M) hdiff',integral_sub hab hbb,hid]
    ring
  refine ⟨fun z => M⁻¹ * (A z - B z),contDiff_const.mul (ha.sub hB),?_⟩
  filter_upwards [he] with z hz
  intro hz'
  rw [← sub_eq_zero.mp (hz hz'),inv_mul_cancel_left₀ (show M ≠ 0 from hm.ne')]


/-- On a neighborhood of each interior point a distributional solution
with smooth forcing has a smooth representative. -/
theorem weakLaplacianRegularity {F H : Coord n → ℝ} {U : Set (Coord n)}
    (ho : IsOpen U) (hF : LocallyIntegrableOn F U (chartLebesgue n))
    (hH : ContDiffOn ℝ ∞ H U)
    (hw : ∀ ψ : Coord n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∫ z, F z * flatLaplace ψ z ∂chartLebesgue n) =
        ∫ z, H z * ψ z ∂chartLebesgue n) {p : Coord n} (hp : p ∈ U) :
    ∃ b : ℝ, 0 < b ∧ closedBall p b ⊆ U ∧ ∃ u : Coord n → ℝ, ContDiff ℝ ∞ u ∧
      ∀ᵐ z ∂chartLebesgue n, z ∈ ball p b → F z = u z := by
  obtain ⟨a,ha,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hp)
  let b := a/3
  have hb : 0 < b := by unfold b; positivity
  let K := closedBall p (b+b)
  have hsK : K ⊆ U := (closedBall_subset_closedBall (by unfold b; linarith : b+b ≤ a)).trans hs
  have hcK : IsCompact K := isCompact_closedBall _ _
  let χ : ContDiffBump p := ⟨b+b,a,by positivity,by unfold b; linarith⟩
  let G := fun z => χ z * H z
  have hG : ContDiff ℝ ∞ G := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ U
    · exact χ.contDiff.contDiffAt.mul (hH.contDiffAt (ho.mem_nhds hz))
    have hn : z ∉ tsupport (χ : Coord n → ℝ) := by
      rw [χ.tsupport_eq]
      exact fun h => hz (hs h)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
    exact mul_eq_zero_of_left hy _
  have hc : HasCompactSupport G := χ.hasCompactSupport.mul_right
  have hcut := (integrable_indicator_iff hcK.measurableSet).mpr
    (hF.integrableOn_compact_subset hsK hcK)
  have hweak : ∀ ψ : Coord n → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ K →
      (∫ z, K.indicator F z * flatLaplace ψ z ∂chartLebesgue n) =
        ∫ z, G z * ψ z ∂chartLebesgue n := by
    intro ψ hψ hsup
    have hψc : HasCompactSupport ψ := hcK.of_isClosed_subset (isClosed_tsupport _) hsup
    refine Eq.trans ?_ ((hw ψ hψ hψc (hsup.trans hsK)).trans ?_)
    · apply integral_congr_ae
      refine ae_of_all _ fun z => ?_
      by_cases hz : z ∈ K
      · simp only [Set.indicator_of_mem hz]
      simp only [laplace_vanish (u := ψ) (fun h => hz (hsup h)),mul_zero]
    · apply integral_congr_ae
      refine ae_of_all _ fun z => ?_
      by_cases hz : z ∈ K
      · simp only [G,χ.one_of_mem_closedBall hz,one_mul]
      have hz' : z ∉ tsupport ψ := fun h => hz (hsup h)
      simp only [image_eq_zero_of_notMem_tsupport hz',mul_zero]
  obtain ⟨u,hu,he⟩ := regular_on_ball (p := p) hb hcut hG hc hweak
  have hsmall : closedBall p b ⊆ K := closedBall_subset_closedBall (by linarith)
  refine ⟨b,hb,hsmall.trans hsK,u,hu,?_⟩
  filter_upwards [he] with z hz
  intro h
  exact (Set.indicator_of_mem (hsmall (ball_subset_closedBall h)) F).symm.trans (hz h)

end ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson
end
