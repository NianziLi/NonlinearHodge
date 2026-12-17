import ComplexFiberBundle.Geometry.Mabuchi.KernelProjection
import ComplexFiberBundle.Geometry.Mabuchi.BergmanBallMean
noncomputable section
open Set Filter MeasureTheory Topology Metric
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman
set_option maxHeartbeats 2400000
variable {n : ℕ} {φ : Coord n → ℝ}

theorem bounded_evaluation (hφ : Continuous φ) :
    ∃ ℓ : Lp ℂ 2 (wVol φ) →L[ℂ] ℂ, ∀ (v : Lp ℂ 2 (wVol φ)) (g : Coord n → ℂ),
      Differentiable ℂ g → v =ᵐ[wVol φ] g → ℓ v = g 0 := by
  let D := ball (0 : Coord n) 1
  have hm : MeasurableSet D := measurableSet_ball
  have hw : Continuous (weight φ) := hφ.neg.rexp
  have hc : Continuous (fun z => ((weight φ z : ℂ))⁻¹) :=
    (Complex.continuous_ofReal.comp hw).inv₀ (fun z =>
      Complex.ofReal_ne_zero.mpr (weight_pos φ z).ne')
  let F := D.indicator (fun z => (weight φ z : ℂ)⁻¹)
  have hl : MemLp F 2 (wVol φ) := by
    apply (memLp_two_iff_integrable_sq_norm
      (hc.measurable.indicator hm).aestronglyMeasurable).mpr
    rw [wVol,integrable_withDensity_iff_integrable_smul' hw.measurable.ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    have hi : IntegrableOn (fun z => weight φ z * ‖(weight φ z : ℂ)⁻¹‖ ^ 2) D volume :=
      ((hw.mul (hc.norm.pow 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Coord n) 1)).mono_set ball_subset_closedBall
    refine (hi.integrable_indicator hm).congr (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ D <;> simp [hz,ENNReal.toReal_ofReal (weight_pos φ z).le]
  have hv : 0 < volume.real D :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : Coord n) zero_lt_one).ne'
      measure_ball_lt_top.ne
  refine ⟨(volume.real D)⁻¹ • innerSL ℂ (hl.toLp F),?_⟩
  intro v g hg he
  have hi : ⟪hl.toLp F,v⟫_ℂ = ∫ z in D, g z := by
    rw [L2.inner_def]
    trans ∫ z, ⟪F z,g z⟫_ℂ ∂wVol φ
    · refine integral_congr_ae ?_
      filter_upwards [hl.coeFn_toLp,he] with z hz hz'
      rw [hz,hz']
    rw [wVol,integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),← integral_indicator hm]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ D
    · have hn : (weight φ z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (weight_pos φ z).ne'
      simp only [ENNReal.toReal_ofReal (weight_pos φ z).le,Complex.real_smul,
        RCLike.inner_apply,F,indicator_of_mem hz,map_inv₀,Complex.conj_ofReal]
      field_simp
    · simp [F,hz]
  rw [smul_apply,innerSL_apply_apply,hi,holomorphic_ball_mean g hg]
  exact inv_smul_smul₀ hv.ne' _

theorem leastMass_attained_aux (hφ : Continuous φ) (hunit : ∃ f, HolUnit φ f)
    (a : ∀ (v : Lp ℂ 2 (wVol φ)) (g : Coord n → ℂ), Differentiable ℂ g →
      v =ᵐ[wVol φ] g → v ∈ bergman φ)
    (b : ∀ v ∈ bergman φ, ∃ f : Coord n → ℂ, Differentiable ℂ f ∧ v =ᵐ[wVol φ] f) :
    ∃ g, HolUnit φ g ∧ mass φ g = leastMass φ ∧ 0 < leastMass φ := by
  obtain ⟨ℓ,hℓ⟩ := bounded_evaluation hφ
  obtain ⟨f,hf,hl,he⟩ := hunit
  obtain ⟨v,hv,h1,hp,hm⟩ := affine_minimum (bergman φ) (testSpace φ).isClosed_orthogonal
    ℓ (hl.toLp f) (a _ f hf hl.coeFn_toLp) ((hℓ _ f hf hl.coeFn_toLp).trans he)
  obtain ⟨g,hg,heq⟩ := b v hv
  have hgu : HolUnit φ g :=
    ⟨hg,(Lp.memLp v).ae_eq heq,(hℓ v g hg heq).symm.trans h1⟩
  have hm' : mass φ g = ‖v‖ ^ 2 := (mass_ae heq).symm.trans (mass_norm v)
  have hmin : mass φ g = leastMass φ := by
    refine le_antisymm ?_ (leastMass_le hgu)
    unfold leastMass
    refine le_csInf ⟨_,g,hgu,rfl⟩ ?_
    rintro _ ⟨k,⟨hk,hkl,hk1⟩,rfl⟩
    rw [hm',← mass_ae hkl.coeFn_toLp,mass_norm]
    exact hm _ (a _ k hk hkl.coeFn_toLp) ((hℓ _ k hk hkl.coeFn_toLp).trans hk1)
  exact ⟨g,hgu,hmin,by rw [← hmin,hm']; exact hp⟩

theorem trial_log_le (hmin : 0 < leastMass φ) {f : Coord n → ℂ}
    (hf : Differentiable ℂ f) (hl : MemLp f 2 (wVol φ)) (hn : f 0 ≠ 0) :
    Real.log (‖f 0‖ ^ 2) - Real.log (mass φ f) ≤ logKernel φ := by
  have hg : HolUnit φ (fun z => (f 0)⁻¹ * f z) :=
    ⟨hf.const_mul _,hl.const_mul _,inv_mul_cancel₀ hn⟩
  have hb := leastMass_le hg
  have he : mass φ (fun z => (f 0)⁻¹ * f z) = mass φ f / ‖f 0‖ ^ 2 := by
    simp only [mass,norm_mul,norm_inv,mul_pow,inv_pow,integral_const_mul,div_eq_inv_mul]
  rw [he] at hb
  have hp := hmin.trans_le hb
  have h0 : 0 < ‖f 0‖ ^ 2 := pow_pos (norm_pos_iff.mpr hn) _
  have hm : 0 < mass φ f := by simpa using (lt_div_iff₀ h0).mp hp
  have hx := Real.log_le_log hmin hb
  rw [Real.log_div hm.ne' h0.ne'] at hx
  unfold logKernel
  linarith

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end