import ComplexFiberBundle.Geometry.HodgeVariation.WeakBarData
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault

set_option maxHeartbeats 2400000
variable {u f : ℂ → ℂ}

theorem memLp_diffC (hu : MemLp u 2 volume) (v : ℂ) (h : ℝ) : MemLp (diffC v h u) 2 volume :=
  ((hu.comp_measurePreserving (measurePreserving_add_right volume (h • v))).sub hu).const_smul h⁻¹

theorem hasCompactSupport_diffC (hu : HasCompactSupport u) (v : ℂ) (h : ℝ) :
    HasCompactSupport (diffC v h u) := by
  apply ((hu.comp_homeomorph (Homeomorph.addRight (h • v))).sub hu).mono'
  intro x hx
  by_contra hn
  have h₀ := image_eq_zero_of_notMem_tsupport hn
  change u (x + h • v) - u x = 0 at h₀
  exact hx (by rw [diffC,h₀,smul_zero])

theorem weakBar_test_integrable (hu : MemLp u 2 volume) (hf : MemLp f 2 volume)
    {φ : ℂ → ℂ} (hp : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    Integrable (fun z => u z * dbar φ z + f z * φ z) := by
  have hc : Continuous (dbar φ) :=
    continuous_iff_continuousAt.mpr fun _ => continuous_dbar (hp.of_le (by simp)).contDiffAt
  have hd : HasCompactSupport (dbar φ) := by
    apply hs.mono'
    intro x hx
    by_contra hn
    exact hx (by simp [dbar,fderiv_of_notMem_tsupport ℝ hn])
  have hd' : MemLp (dbar φ) 2 volume := hc.memLp_of_hasCompactSupport hd
  have hp' : MemLp φ 2 volume := hp.continuous.memLp_of_hasCompactSupport hs
  exact (hu.integrable_mul hd').add (hf.integrable_mul hp')

private lemma translate_deriv (φ : ℂ → ℂ) (a z : ℂ) :
    dbar (fun w => φ (w + a)) z = dbar φ (z + a) := by
  simp only [dbar,fderiv_comp_add_right]

theorem WeakBar.translate (hw : WeakBar univ u f) (a : ℂ) :
    WeakBar univ (fun z => u (z+a)) (fun z => f (z+a)) := by
  intro φ hp hs _
  have h := hw (fun z => φ (z + -a)) (hp.comp (contDiff_id.add contDiff_const))
    (hs.comp_homeomorph (Homeomorph.addRight (-a))) (subset_univ _)
  simp_rw [translate_deriv] at h
  rw [← integral_add_right_eq_self
    (fun z => u z * dbar φ (z + -a) + f z * φ (z + -a)) a] at h
  simpa only [add_neg_cancel_right] using h

theorem WeakBar.diff (hw : WeakBar univ u f) (hu : MemLp u 2 volume) (hf : MemLp f 2 volume)
    (v : ℂ) (h : ℝ) : WeakBar univ (diffC v h u) (diffC v h f) := by
  intro φ hp hs ht
  have h₁ := weakBar_test_integrable
    (hu.comp_measurePreserving (measurePreserving_add_right volume (h • v)))
    (hf.comp_measurePreserving (measurePreserving_add_right volume (h • v))) hp hs
  simp only [Function.comp_apply] at h₁
  have h₂ := weakBar_test_integrable hu hf hp hs
  have he (z : ℂ) :
      diffC v h u z * dbar φ z + diffC v h f z * φ z =
        h⁻¹ • ((u (z + h • v) * dbar φ z + f (z + h • v) * φ z) -
          (u z * dbar φ z + f z * φ z)) := by
    simp only [diffC, Complex.real_smul]
    ring
  simp_rw [he]
  rw [integral_smul, integral_sub h₁ h₂]
  change h⁻¹ • ((∫ z, u (z+h•v) * dbar φ z + f (z+h•v) * φ z) - _) = 0
  rw [hw.translate (h • v) φ hp hs ht,hw φ hp hs ht,sub_zero,smul_zero]

end ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
end

noncomputable section
open MeasureTheory Set Filter FourierTransform
open scoped Topology ContDiff SchwartzMap RealInnerProductSpace
namespace ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
set_option maxHeartbeats 2400000

variable {u f : ℂ → ℂ}

theorem compact_integrable (hu : MemLp u 2 volume) (hs : HasCompactSupport u) :
    Integrable u :=
  ((hu.locallyIntegrable (by norm_num)).integrableOn_isCompact hs).integrable_of_forall_notMem_eq_zero
    (fun _ h => image_eq_zero_of_notMem_tsupport h)

private theorem fourier_L2_pair (hu : MemLp u 2 volume) (hi : Integrable u)
    (φ : 𝓢(ℂ,ℂ)) :
    (∫ x, φ x • (𝓕 (hu.toLp u)) x) = ∫ x, φ x • 𝓕 u x := by
  have h₁ : (∫ x, φ x • (𝓕 (hu.toLp u)) x) = ∫ x, 𝓕 φ x • hu.toLp u x := by
    rw [← Lp.toTemperedDistribution_apply,← Lp.fourier_toTemperedDistribution_eq,
      TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply]
  have h₂ : (∫ x, 𝓕 φ x • u x) = ∫ x, φ x • 𝓕 u x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℂ)
      Real.continuous_fourierChar continuous_inner φ.integrable hi
  refine h₁.trans (Eq.trans ?_ h₂)
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [hx]

/-- On functions in both L¹ and L², the Plancherel isometry is represented
by the usual Fourier integral. -/
theorem fourier_L2_ae (hu : MemLp u 2 volume) (hi : Integrable u) :
    (fun x : ℂ => 𝓕 (hu.toLp u) x) =ᵐ[volume] 𝓕 u := by
  have hc : Continuous (𝓕 u) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ ℂ) Real.continuous_fourierChar
      continuous_inner hi
  have hv := Lp.memLp (𝓕 (hu.toLp u))
  refine ae_eq_of_integral_contDiff_smul_eq
    (hv.locallyIntegrable (by norm_num)) hc.locallyIntegrable ?_
  intro φ hφ hs
  have hs' : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hs.comp_left rfl
  have hφ' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  simpa [Complex.real_smul] using fourier_L2_pair hu hi (hs'.toSchwartzMap hφ')

theorem lpNorm_le_of_fourier (hu : MemLp u 2 volume) (hf : MemLp f 2 volume)
    (hi : Integrable u) (hj : Integrable f) {C : ℝ}
    (h : ∀ w, ‖𝓕 u w‖ ≤ C * ‖𝓕 f w‖) :
    lpNorm u 2 volume ≤ C * lpNorm f 2 volume := by
  have ht : ‖𝓕 (hu.toLp u)‖ ≤ C * ‖𝓕 (hf.toLp f)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [fourier_L2_ae hu hi,fourier_L2_ae hf hj] with w hw hw'
    rw [hw,hw']
    exact h w
  simpa only [Lp.norm_fourier_eq,Lp.norm_toLp,toReal_eLpNorm] using ht

end ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
end

noncomputable section
open Complex MeasureTheory Set Filter Real FourierTransform
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
set_option maxHeartbeats 2400000

/-- The negative phase convention of the Fourier integral. -/
def wave (w z : ℂ) : ℂ := Real.fourierChar (-⟪w,z⟫)

lemma wave_smooth (w : ℂ) : ContDiff ℝ ∞ (wave w) := by
  unfold wave
  simp_rw [Real.fourierChar_apply]
  have hs : ContDiff ℝ ∞ (fun z => 2 * π * -⟪w,z⟫) :=
    contDiff_const.mul (innerSL ℝ w).contDiff.neg
  exact ((Complex.ofRealCLM.contDiff.comp hs).mul contDiff_const).cexp

lemma wave_fderiv (w z v : ℂ) :
    fderiv ℝ (wave w) z v = -↑⟪w,v⟫ * (2 * π * I * wave w z) := by
  let L : ℂ →L[ℝ] ℝ := innerSL ℝ w
  have hd := (Real.hasDerivAt_fourierChar (-L z)).hasFDerivAt.comp z
    L.hasFDerivAt.neg
  have he := congrArg (fun g : ℂ →L[ℝ] ℂ => g v) hd.fderiv
  change fderiv ℝ (wave w) z v = (-L v) • (2 * π * I * wave w z) at he
  rw [he,Complex.real_smul,Complex.ofReal_neg]
  rfl

lemma wave_dbar (w z : ℂ) : dbar (wave w) z = -(π * I * w) * wave w z := by
  have h₁ : ⟪w,(1:ℂ)⟫ = w.re := by simp [Complex.inner]
  have hI : ⟪w,I⟫ = w.im := by simp [Complex.inner]
  rw [dbar,wave_fderiv,wave_fderiv,h₁,hI,smul_eq_mul,smul_eq_mul]
  linear_combination -(π * I * wave w z) * Complex.re_add_im w

lemma fourier_wave (u : ℂ → ℂ) (w : ℂ) :
    𝓕 u w = ∫ z, wave w z * u z := by
  rw [Real.fourier_eq]
  exact integral_congr_ae (ae_of_all _ fun z => by
    change (Real.fourierChar (-⟪z,w⟫) : ℂ) * u z = _
    rw [real_inner_comm]
    rfl)

lemma wave_integrable {u : ℂ → ℂ} (hu : Integrable u) (w : ℂ) :
    Integrable (fun z => wave w z * u z) := by
  have h := (Real.fourierIntegral_convergent_iff w).mpr hu
  refine h.congr (ae_of_all _ fun z => ?_)
  change (Real.fourierChar (-⟪z,w⟫) : ℂ) * u z = _
  rw [real_inner_comm]
  rfl

variable {u f : ℂ → ℂ}

/-- Compact support allows the exact Fourier character to be used as a test
by a cutoff equal to one in a neighborhood of both supports. -/
lemma WeakBar.fourier (hw : WeakBar univ u f) (hu : Integrable u) (hf : Integrable f)
    (huc : HasCompactSupport u) (hfc : HasCompactSupport f) (w : ℂ) :
    𝓕 f w = π * I * w * 𝓕 u w := by
  have hc : IsCompact (tsupport u ∪ tsupport f) := huc.union hfc
  obtain ⟨r,hr,hs⟩ := hc.isBounded.subset_ball_lt 0 0
  let b : ContDiffBump (0:ℂ) := ⟨r,r+1,hr,by linarith⟩
  let φ : ℂ → ℂ := fun z => (b z:ℂ) * wave w z
  have hp : ContDiff ℝ ∞ φ := (Complex.ofRealCLM.contDiff.comp b.contDiff).mul (wave_smooth w)
  have hb : HasCompactSupport (Complex.ofRealCLM ∘ b) := b.hasCompactSupport.comp_left rfl
  have hφ : HasCompactSupport φ := hb.mul_right
  have h := hw φ hp hφ (subset_univ _)
  have he (z : ℂ) : u z * dbar φ z + f z * φ z =
      wave w z * f z - π * I * w * (wave w z * u z) := by
    by_cases hz : z ∈ tsupport u ∪ tsupport f
    · have ht : φ =ᶠ[𝓝 z] wave w := by
        filter_upwards [b.eventuallyEq_one_of_mem_ball (hs hz)] with x hx
        change b x = 1 at hx
        simp [φ,hx]
      rw [dbar_congr ht,ht.self_of_nhds,wave_dbar]
      ring
    · have h₁ : u z = 0 := image_eq_zero_of_notMem_tsupport fun hh => hz (Or.inl hh)
      have h₂ : f z = 0 := image_eq_zero_of_notMem_tsupport fun hh => hz (Or.inr hh)
      simp [h₁,h₂]
  simp_rw [he] at h
  rw [integral_sub (wave_integrable hf w) ((wave_integrable hu w).const_mul _),
    integral_const_mul,← fourier_wave,← fourier_wave] at h
  exact sub_eq_zero.mp h

end ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
end

noncomputable section
open Complex MeasureTheory Set Filter Real FourierTransform
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
set_option maxHeartbeats 2400000

variable {u f : ℂ → ℂ}

private lemma wave_add (w x a : ℂ) : wave w (x + a) = wave w x * wave w a := by
  simp only [wave,Real.fourierChar_apply,inner_add_right,neg_add,mul_add,ofReal_add,add_mul,
    Complex.exp_add]

private lemma phase_estimate (w v : ℂ) (h : ℝ) :
    ‖wave w (-(h • v)) - 1‖ ≤ 2 * π * (|h| * (‖w‖ * ‖v‖)) := by
  rw [wave,inner_neg_right,neg_neg,Real.fourierChar_apply,mul_comm _ I]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [real_inner_smul_right, Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π),abs_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)) (by positivity)

private lemma translate_fourier (u : ℂ → ℂ) (a w : ℂ) :
    𝓕 (fun x => u (x+a)) w = wave w (-a) * 𝓕 u w := by
  rw [fourier_wave,fourier_wave,← integral_const_mul]
  rw [← integral_add_right_eq_self (fun x => wave w (-a) * (wave w x * u x)) a]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [mul_left_comm,← mul_assoc,← wave_add,add_neg_cancel_right])

lemma fourier_diffC (hi : Integrable u) (v : ℂ) (h : ℝ) (w : ℂ) :
    𝓕 (diffC v h u) w = h⁻¹ • ((wave w (-(h • v)) - 1) * 𝓕 u w) := by
  have ht : Integrable (fun x => u (x + h • v)) :=
    (measurePreserving_add_right volume (h • v)).integrable_comp_of_integrable hi
  have he (z : ℂ) : wave w z * diffC v h u z =
      h⁻¹ • (wave w z * u (z + h • v) - wave w z * u z) := by
    rw [diffC,mul_smul_comm,mul_sub]
  rw [fourier_wave]
  simp_rw [he]
  rw [integral_smul,integral_sub (wave_integrable ht w) (wave_integrable hi w),
    ← fourier_wave,← fourier_wave,translate_fourier,sub_mul,one_mul]

private lemma multiplier_estimate (v w : ℂ) (h : ℝ) (U : ℂ) :
    ‖h⁻¹ • ((wave w (-(h • v)) - 1) * U)‖ ≤ 2 * ‖v‖ * ‖π * I * w * U‖ := by
  by_cases hh : h = 0
  · simp [hh]; positivity
  rw [norm_smul,norm_inv,Real.norm_eq_abs,norm_mul]
  calc
    _ ≤ |h|⁻¹ * ((2 * π * (|h| * (‖w‖ * ‖v‖))) * ‖U‖) := by
      gcongr
      exact phase_estimate w v h
    _ = 2 * ‖v‖ * ‖π * I * w * U‖ := by
      simp only [norm_mul,norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
      field_simp

/-- In the plane the Fourier symbol of the antiholomorphic derivative at w
has modulus π times the norm of w. The translation difference quotient is
therefore controlled in L² also for a merely weak solution. -/
theorem lpNorm_diffC_le (hu : MemLp u 2 volume) (hf : MemLp f 2 volume)
    (huc : HasCompactSupport u) (hfc : HasCompactSupport f)
    (hw : WeakBar univ u f) (v : ℂ) (h : ℝ) :
    lpNorm (diffC v h u) 2 volume ≤ 2 * ‖v‖ * lpNorm f 2 volume := by
  have hi := compact_integrable hu huc
  have hj := compact_integrable hf hfc
  have hd := memLp_diffC hu v h
  apply lpNorm_le_of_fourier hd hf (compact_integrable hd (hasCompactSupport_diffC huc v h)) hj
  intro w
  rw [fourier_diffC hi,hw.fourier hi hj huc hfc]
  exact multiplier_estimate v w h _

end ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
end
