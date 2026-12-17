import ComplexFiberBundle.Geometry.Mabuchi.BergmanBallMean

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

open Real Metric

/-- A rotationally invariant weight can be kept in the averaging
argument. The integration set need only be contained in a compact
set and preserved by the simultaneous rotations. -/
theorem weighted_moment (g : Coord n → ℂ) (hg : Differentiable ℂ g)
    (h0 : g 0 = 1) (U : Coord n → ℝ) (hU : Continuous U)
    (hi : ∀ a : ℂ, ‖a‖ = 1 → ∀ z, U (a • z) = U z)
    (D : Set (Coord n)) {K : Set (Coord n)} (hK : IsCompact K) (hDK : D ⊆ K)
    (hD : ∀ a : ℂ, ‖a‖ = 1 → (fun z : Coord n => a • z) ⁻¹' D = D) :
    (∫ z in D, g z * (U z : ℂ)) = ∫ z in D, (U z : ℂ) := by
  let f := fun (z : Coord n) (θ : ℝ) => g (circleMap 0 1 θ • z) * (U z : ℂ)
  have hc : Continuous (Function.uncurry f) :=
    (hg.continuous.comp (((continuous_circleMap 0 1).comp continuous_snd).smul
      continuous_fst)).mul (Complex.continuous_ofReal.comp (hU.comp continuous_fst))
  have hf : Integrable (Function.uncurry f)
      ((volume.restrict D).prod (volume.restrict (Ioc (0:ℝ) (2*π)))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (hK.prod isCompact_Icc)).mono_set
      (Set.prod_mono hDK Ioc_subset_Icc_self)
  have hs := integral_integral_swap hf
  have h1 (z : Coord n) : (∫ θ in Ioc (0:ℝ) (2*π), f z θ) = (2 * π) • (U z : ℂ) := by
    unfold f
    rw [integral_mul_const,mean_on_orbit g hg,h0,smul_mul_assoc,one_mul]
  have h2 (θ : ℝ) : (∫ z in D, f z θ) = ∫ z in D, g z * (U z : ℂ) := by
    let a := circleMap 0 1 θ
    have ha : ‖a‖ = 1 := by simp [a,norm_circleMap_zero]
    have hh := (rotation_preserving a ha).setIntegral_preimage_emb
      (rotation_embedding a ha) (fun z => g z * (U z : ℂ)) D
    simpa only [hD a ha,hi a ha] using hh
  simp_rw [h1,h2] at hs
  rw [integral_smul,setIntegral_const,Real.volume_real_Ioc,sub_zero,
    max_eq_left (by positivity)] at hs
  exact smul_right_injective ℂ (by positivity : 2 * π ≠ 0) hs.symm

theorem weighted_lower (g : Coord n → ℂ) (hg : Differentiable ℂ g)
    (h0 : g 0 = 1) (U : Coord n → ℝ) (hU : Continuous U) (hn : ∀ z, 0 ≤ U z)
    (hi : ∀ a : ℂ, ‖a‖ = 1 → ∀ z, U (a • z) = U z)
    (D : Set (Coord n)) {K : Set (Coord n)} (hK : IsCompact K) (hDK : D ⊆ K)
    (hD : ∀ a : ℂ, ‖a‖ = 1 → (fun z : Coord n => a • z) ⁻¹' D = D) :
    (∫ z in D, U z) ≤ ∫ z in D, ‖g z‖ ^ 2 * U z := by
  have hG : IntegrableOn (fun z => g z * (U z : ℂ)) D :=
    ((hg.continuous.mul (Complex.continuous_ofReal.comp hU)).continuousOn.integrableOn_compact
      hK).mono_set hDK
  have h₂ : IntegrableOn (fun z => ‖g z‖ ^ 2 * U z) D :=
    (((hg.continuous.norm.pow 2).mul hU).continuousOn.integrableOn_compact hK).mono_set hDK
  have h₁ : IntegrableOn U D := (hU.continuousOn.integrableOn_compact hK).mono_set hDK
  have hC : IntegrableOn (fun z => (U z : ℂ)) D :=
    ((Complex.continuous_ofReal.comp hU).continuousOn.integrableOn_compact hK).mono_set hDK
  have hr : (∫ z in D, (g z * (U z : ℂ)).re) = ∫ z in D, U z := by
    exact (integral_re hG).trans
      ((congrArg Complex.re (weighted_moment g hg h0 U hU hi D hK hDK hD)).trans
        (integral_re hC).symm)
  have he : Integrable (fun z => 2 * (g z * (U z : ℂ)).re) (volume.restrict D) :=
    hG.re.const_mul 2
  have hm : (∫ z in D, 2 * (g z * (U z : ℂ)).re) ≤
      ∫ z in D, ‖g z‖ ^ 2 * U z + U z := by
    refine integral_mono he (h₂.add h₁) ?_
    intro z
    change 2 * (g z * (U z : ℂ)).re ≤ ‖g z‖ ^ 2 * U z + U z
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.sq_norm,Complex.normSq_apply]
    nlinarith [mul_nonneg (sq_nonneg ((g z).re - 1)) (hn z),
      mul_nonneg (sq_nonneg (g z).im) (hn z)]
  rw [integral_const_mul,hr,integral_add h₂ h₁] at hm
  linarith

theorem weighted_ball_lower (g : Coord n → ℂ) (hg : Differentiable ℂ g)
    (h0 : g 0 = 1) (U : Coord n → ℝ) (hU : Continuous U) (hn : ∀ z, 0 ≤ U z)
    (hi : ∀ a : ℂ, ‖a‖ = 1 → ∀ z, U (a • z) = U z) (r : ℝ) :
    (∫ z in ball (0 : Coord n) r, U z) ≤ ∫ z in ball (0 : Coord n) r, ‖g z‖ ^ 2 * U z := by
  apply weighted_lower g hg h0 U hU hn hi _ (isCompact_closedBall _ _) ball_subset_closedBall
  intro a ha
  ext z
  simp [mem_ball,norm_smul,ha]

theorem weighted_closedBall_lower (g : Coord n → ℂ) (hg : Differentiable ℂ g)
    (h0 : g 0 = 1) (U : Coord n → ℝ) (hU : Continuous U) (hn : ∀ z, 0 ≤ U z)
    (hi : ∀ a : ℂ, ‖a‖ = 1 → ∀ z, U (a • z) = U z) (r : ℝ) :
    (∫ z in closedBall (0 : Coord n) r, U z) ≤
      ∫ z in closedBall (0 : Coord n) r, ‖g z‖ ^ 2 * U z := by
  apply weighted_lower g hg h0 U hU hn hi _ (isCompact_closedBall _ _) (Subset.refl _)
  intro a ha
  ext z
  simp [mem_closedBall,norm_smul,ha]

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
