import ComplexFiberBundle.Geometry.Mabuchi.BergmanKernel
import ComplexFiberBundle.Geometry.Mabuchi.BergmanWeightedMean
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {φ : Coord n → ℝ} {P f : Coord n → ℂ}

/-- The real part of the holomorphic phase is precisely the logarithm
of the squared modulus of the trial function. -/
lemma trial_identity (a r : ℝ) (p : ℂ) :
    Real.exp (a + p.re - r) = Real.exp a * (‖Complex.exp (p / 2)‖ ^ 2 * Real.exp (-r)) := by
  have hp : (p / 2).re = p.re / 2 := by
    simp
  rw [Complex.norm_exp,hp,sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

private lemma trial_integrable_iff (hφ : Continuous φ) (hf : Continuous f) :
    MemLp f 2 (wVol φ) ↔ Integrable (fun w => ‖f w‖ ^ 2 * weight φ w) := by
  have h : Continuous (weight φ) := Real.continuous_exp.comp hφ.neg
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable,wVol,
    integrable_withDensity_iff h.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weight_pos φ _).le]

/-- A trial section simultaneously bounds the normalized least mass
and witnesses that the admissible class is nonempty. -/
theorem trial_upper (hφ : Continuous φ) (hP : Differentiable ℂ P)
    (h0 : P 0 = 0) (a : ℝ)
    (hi : Integrable (fun w => Real.exp (a + (P w).re - φ w))) :
    Real.exp a * leastMass φ ≤ (∫ w, Real.exp (a + (P w).re - φ w)) ∧
      ∃ f, HolUnit φ f := by
  let g := fun w => Complex.exp (P w / 2)
  have hd : Differentiable ℂ (fun w => P w / 2) := by
    simp_rw [div_eq_mul_inv]
    exact hP.mul (differentiable_const _)
  have hg : Differentiable ℂ g := hd.cexp
  have he (w : Coord n) : Real.exp (a + (P w).re - φ w) =
      Real.exp a * (‖g w‖ ^ 2 * weight φ w) := trial_identity _ _ _
  have hm : MemLp g 2 (wVol φ) := by
    apply (trial_integrable_iff hφ hg.continuous).mpr
    apply (hi.div_const (Real.exp a)).congr
    filter_upwards with w
    rw [he,mul_div_cancel_left₀ _ (Real.exp_pos a).ne']
  have hu : HolUnit φ g := ⟨hg,hm,by simp [g,h0]⟩
  refine ⟨?_,g,hu⟩
  simp_rw [he]
  rw [integral_const_mul,← mass_density hφ]
  exact mul_le_mul_of_nonneg_left (leastMass_le hu) (Real.exp_pos a).le

/-- The opposite exponential gauge reduces the lower bound on a
bounded rotation-invariant set to the weighted mean inequality. -/
theorem trial_lower_mass (hφ : Continuous φ) (hP : Differentiable ℂ P)
    (h0 : P 0 = 0) (a : ℝ) (U : Coord n → ℝ) (hU : Continuous U) (hn : ∀ z, 0 ≤ U z)
    (hi : ∀ α : ℂ, ‖α‖ = 1 → ∀ z, U (α • z) = U z)
    (D : Set (Coord n)) {K : Set (Coord n)} (hK : IsCompact K) (hDK : D ⊆ K)
    (hD : ∀ α : ℂ, ‖α‖ = 1 → (fun z : Coord n => α • z) ⁻¹' D = D)
    (hm : MeasurableSet D)
    (he : ∀ w ∈ D, U w ≤ Real.exp (a + (P w).re - φ w))
    (hf : HolUnit φ f) : (∫ w in D, U w) ≤ Real.exp a * mass φ f := by
  let g := fun w => f w * Complex.exp (-(P w / 2))
  have hd : Differentiable ℂ (fun w => P w / 2) := by
    simp_rw [div_eq_mul_inv]
    exact hP.mul (differentiable_const _)
  have hg : Differentiable ℂ g := hf.1.mul hd.neg.cexp
  have hz : g 0 = 1 := by simp [g,h0,hf.2.2]
  have hge (w : Coord n) : g w * Complex.exp (P w / 2) = f w := by
    rw [show g w = f w * Complex.exp (-(P w / 2)) from rfl,mul_assoc,
      ← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]
  let F := fun w => Real.exp a * (‖f w‖ ^ 2 * weight φ w)
  have hF : Integrable F :=
    ((trial_integrable_iff hφ hf.1.continuous).mp hf.2.1).const_mul _
  have hFpos : ∀ w, 0 ≤ F w := fun w =>
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (sq_nonneg _) (weight_pos _ _).le)
  have hG : IntegrableOn (fun w => ‖g w‖ ^ 2 * U w) D :=
    (((hg.continuous.norm.pow 2).mul hU).continuousOn.integrableOn_compact hK).mono_set hDK
  rw [mass_density hφ,← integral_const_mul]
  refine (weighted_lower g hg hz U hU hn hi D hK hDK hD).trans ?_
  refine (setIntegral_mono_on hG hF.integrableOn hm ?_).trans
    (setIntegral_le_integral hF (Eventually.of_forall hFpos))
  intro w hw
  refine (mul_le_mul_of_nonneg_left (he w hw) (sq_nonneg _)).trans_eq ?_
  have hh := congrArg (fun x : ℂ => ‖x‖ ^ 2) (hge w)
  rw [norm_mul,mul_pow] at hh
  unfold F weight
  rw [trial_identity,← hh]
  ring

theorem trial_lower (hφ : Continuous φ) (hP : Differentiable ℂ P)
    (h0 : P 0 = 0) (a : ℝ) (U : Coord n → ℝ) (hU : Continuous U) (hn : ∀ z, 0 ≤ U z)
    (hi : ∀ α : ℂ, ‖α‖ = 1 → ∀ z, U (α • z) = U z)
    (D : Set (Coord n)) {K : Set (Coord n)} (hK : IsCompact K) (hDK : D ⊆ K)
    (hD : ∀ α : ℂ, ‖α‖ = 1 → (fun z : Coord n => α • z) ⁻¹' D = D)
    (hm : MeasurableSet D)
    (he : ∀ w ∈ D, U w ≤ Real.exp (a + (P w).re - φ w))
    (hex : ∃ f, HolUnit φ f) : (∫ w in D, U w) ≤ Real.exp a * leastMass φ := by
  obtain ⟨g,hg⟩ := hex
  rw [mul_comm,← div_le_iff₀ (Real.exp_pos a)]
  refine le_csInf ⟨_,g,hg,rfl⟩ ?_
  rintro _ ⟨u,hu,rfl⟩
  rw [div_le_iff₀ (Real.exp_pos a),mul_comm]
  exact trial_lower_mass hφ hP h0 a U hU hn hi D hK hDK hD hm he hu

theorem trial_lower_bounded (hφ : Continuous φ) (hP : Differentiable ℂ P)
    (h0 : P 0 = 0) (a : ℝ) (U : Coord n → ℝ) (hU : Continuous U) (hn : ∀ z, 0 ≤ U z)
    (hi : ∀ α : ℂ, ‖α‖ = 1 → ∀ z, U (α • z) = U z)
    (D : Set (Coord n)) (hb : Bornology.IsBounded D)
    (hD : ∀ α : ℂ, ‖α‖ = 1 → (fun z : Coord n => α • z) ⁻¹' D = D)
    (hm : MeasurableSet D)
    (he : ∀ w ∈ D, U w ≤ Real.exp (a + (P w).re - φ w))
    (hex : ∃ f, HolUnit φ f) : (∫ w in D, U w) ≤ Real.exp a * leastMass φ :=
  trial_lower hφ hP h0 a U hU hn hi D hb.isCompact_closure subset_closure hD hm he hex

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end