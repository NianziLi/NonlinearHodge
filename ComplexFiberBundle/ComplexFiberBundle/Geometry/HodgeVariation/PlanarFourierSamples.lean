import Mathlib
import ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault

noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap RealInnerProductSpace Real
namespace ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open FourierTransform LineDeriv Complex

/-- The planar antiholomorphic derivative in the Schwartz space. -/
def schwartzDbar (f : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) :=
  (2:ℂ)⁻¹ • (∂_{(1:ℂ)} f + I • ∂_{I} f)

theorem schwartzDbar_coe (f : 𝓢(ℂ, ℂ)) : ⇑(schwartzDbar f) = dbar ⇑f := rfl

private lemma fourier_line (f : 𝓢(ℂ, ℂ)) (a ξ : ℂ) :
    𝓕 (∂_{a} f) ξ = (2 * π * I) * (inner ℝ ξ a : ℂ) * 𝓕 f ξ := by
  have h : (inner ℝ · a).HasTemperateGrowth := ((innerSL ℝ).flip a).hasTemperateGrowth
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  change (2 * π * I) *
    (SchwartzMap.smulLeftCLM ℂ (inner ℝ · a) (𝓕 f)) ξ = _
  rw [SchwartzMap.smulLeftCLM_apply_apply h,Complex.real_smul,← mul_assoc]

theorem fourier_schwartzDbar (f : 𝓢(ℂ, ℂ)) (ξ : ℂ) :
    𝓕 (schwartzDbar f) ξ = π * I * ξ * 𝓕 f ξ := by
  have h₁ : inner ℝ ξ 1 = ξ.re := by
    change ((1:ℂ) * star ξ).re = _
    simp
  have h₂ : inner ℝ ξ I = ξ.im := by
    change (I * star ξ).re = _
    simp
  rw [schwartzDbar, FourierTransform.fourier_smul, FourierTransform.fourier_add, FourierTransform.fourier_smul]
  change (2:ℂ)⁻¹ * (𝓕 (∂_{(1:ℂ)} f) ξ + I * 𝓕 (∂_{I} f) ξ) = _
  rw [fourier_line,fourier_line,h₁,h₂]
  calc
    _ = π * I * (ξ.re + ξ.im * I) * 𝓕 f ξ := by ring
    _ = _ := by rw [Complex.re_add_im]

theorem norm_fourier_schwartzDbar (f : 𝓢(ℂ, ℂ)) (ξ : ℂ) :
    ‖𝓕 (schwartzDbar f) ξ‖ = π * ‖ξ‖ * ‖𝓕 f ξ‖ := by
  rw [fourier_schwartzDbar,norm_mul,norm_mul,norm_mul,norm_I,mul_one,
    Complex.norm_of_nonneg Real.pi_pos.le]

/-- Plancherel in the real-valued norm convention for unbundled functions. -/
theorem schwartz_plancherel (f : 𝓢(ℂ, ℂ)) :
    lpNorm ⇑(𝓕 f : 𝓢(ℂ, ℂ)) 2 volume = lpNorm ⇑f 2 volume := by
  simpa only [SchwartzMap.norm_toLp,toReal_eLpNorm] using
    SchwartzMap.norm_fourier_toL2_eq f

end ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
end

noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap RealInnerProductSpace Real
namespace ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {K : Set ℂ} {C : ℝ}

private theorem compact_integral_bound (hK : IsCompact K) (f : 𝓢(ℂ, ℂ))
    (hs : tsupport ⇑f ⊆ K) (hn : lpNorm ⇑f 2 volume ≤ C) :
    (∫ x, ‖f x‖) ≤ (∫ x : ℂ, K.indicator (fun _ => (1 : ℝ)) x) + C^2 := by
  let χ := K.indicator (fun _ => (1 : ℝ))
  have hi : Integrable χ volume :=
    memLp_one_iff_integrable.mp (memLp_indicator_const 1 hK.measurableSet.nullMeasurableSet
      (1 : ℝ) (Or.inr hK.measure_lt_top.ne))
  have hi' : Integrable (fun x => ‖f x‖ ^ 2) volume := by
    simpa using (f.memLp 2 volume).integrable_norm_rpow (by norm_num) (by simp)
  have he : lpNorm ⇑f 2 volume = Real.sqrt (∫ x, ‖f x‖ ^ 2) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
      f.continuous.aestronglyMeasurable, Real.sqrt_eq_rpow]
    norm_num
  have hsq : (∫ x, ‖f x‖ ^ 2) ≤ C^2 := by
    have h := pow_le_pow_left₀ lpNorm_nonneg hn 2
    rw [he,Real.sq_sqrt (by exact integral_nonneg fun _ => sq_nonneg _)] at h
    exact h
  have hm : ∀ x, ‖f x‖ ≤ χ x + ‖f x‖ ^ 2 := by
    intro x
    by_cases hx : x ∈ K
    · rw [show χ x = 1 from indicator_of_mem hx _]
      nlinarith [sq_nonneg (‖f x‖ - 1)]
    have hx' : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
    simp [χ,indicator_of_notMem hx,hx']
  refine (integral_mono f.integrable.norm (hi.add hi') hm).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi hi']
  exact add_le_add le_rfl hsq

/-- Compact support and a common L² bound give a uniform bound and a
common Lipschitz constant for the Fourier transforms. -/
theorem fourier_equi_bounds (hK : IsCompact K) (C : ℝ) :
    ∃ M L : ℝ, 0 < L ∧ ∀ f : 𝓢(ℂ, ℂ), tsupport ⇑f ⊆ K → lpNorm ⇑f 2 volume ≤ C →
      (∀ ξ, ‖𝓕 f ξ‖ ≤ M) ∧ (∀ ξ η, dist (𝓕 f ξ) (𝓕 f η) ≤ L * dist ξ η) := by
  obtain ⟨R,hR,hr⟩ := hK.isBounded.exists_pos_norm_le
  let M := (∫ x : ℂ, K.indicator (fun _ => (1 : ℝ)) x) + C^2
  let a := 2 * π * ‖innerSL ℝ (E := ℂ)‖ * R
  have ha : 0 ≤ a := by unfold a; positivity
  let L := a * M
  refine ⟨M,|L| + 1,by positivity,?_⟩
  intro f hs hn
  have hi : (∫ x, ‖f x‖) ≤ M := compact_integral_bound hK f hs hn
  refine ⟨fun ξ => (Real.norm_fourier_le_integral_norm ⇑f ξ).trans hi,?_⟩
  have hi' : Integrable (fun x => ‖x‖ * ‖f x‖) volume := by
    simpa using f.integrable_pow_mul volume 1
  have hd (ξ : ℂ) : ‖fderiv ℝ ⇑(𝓕 f : 𝓢(ℂ, ℂ)) ξ‖ ≤ |L| + 1 := by
    change ‖fderiv ℝ (𝓕 ⇑f) ξ‖ ≤ _
    rw [Real.fderiv_fourier f.integrable hi']
    refine (Real.norm_fourier_le_integral_norm _ ξ).trans ?_
    have hmul (x : ℂ) :
        ‖VectorFourier.fourierSMulRight (innerSL ℝ) ⇑f x‖ ≤ a * ‖f x‖ := by
      refine (VectorFourier.norm_fourierSMulRight_le _ _ _).trans ?_
      by_cases hx : x ∈ K
      · unfold a
        gcongr
        exact hr x hx
      have hx' : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
      simp [hx']
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (f.integrable.norm.const_mul a) (Eventually.of_forall hmul)).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hi ha).trans
      ((le_abs_self L).trans (le_add_of_nonneg_right zero_le_one))
  intro ξ η
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (𝓕 f : 𝓢(ℂ, ℂ)).differentiable y) (fun y _ => hd y) (mem_univ η) (mem_univ ξ)

/-- Finitely many quantized samples determine each transform on a fixed
frequency ball to any prescribed uniform accuracy. -/
theorem finite_frequency_samples {ι : Type} (F : ι → ℂ → ℂ)
    {M L : ℝ} (hL : 0 < L) (hm : ∀ i ξ, ‖F i ξ‖ ≤ M)
    (hl : ∀ i ξ η, dist (F i ξ) (F i η) ≤ L * dist ξ η)
    (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (β : Type) (_ : Fintype β) (c : ι → β), ∀ i j, c i = c j →
      ∀ ξ ∈ closedBall (0:ℂ) R, dist (F i ξ) (F j ξ) ≤ δ := by
  classical
  obtain ⟨P,_,hp,hP⟩ := (isCompact_closedBall (0:ℂ) R).finite_cover_balls
    (show 0 < δ/4/L by positivity)
  obtain ⟨Q,_,hq,hQ⟩ := (isCompact_closedBall (0:ℂ) M).finite_cover_balls
    (show 0 < δ/4 by positivity)
  let := hp.fintype
  let := hq.fintype
  have hex (i : ι) (a : P) : ∃ b : Q, dist (F i a.val) b.val < δ/4 := by
    obtain ⟨b,hb⟩ := mem_iUnion.mp (hQ (mem_closedBall.mpr (by
      rw [dist_zero_right]; exact hm i a.val)))
    obtain ⟨hb',h⟩ := mem_iUnion.mp hb
    exact ⟨⟨b,hb'⟩,mem_ball.mp h⟩
  choose c hc using hex
  refine ⟨P → Q,inferInstance,c,?_⟩
  intro i j he ξ hξ
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hP hξ)
  obtain ⟨ha',h⟩ := mem_iUnion.mp ha
  let p : P := ⟨a,ha'⟩
  have hclose (k : ι) : dist (F k ξ) (F k a) < δ/4 :=
    (hl k ξ a).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hL).mp (mem_ball.mp h))
  have hi : dist (F i ξ) (c i p).val ≤ δ/2 := by
    refine (dist_triangle _ (F i a) _).trans ?_
    have hh : dist (F i a) (c i p).val < δ/4 := hc i p
    linarith only [hclose i,hh]
  have hj : dist (F j ξ) (c j p).val ≤ δ/2 := by
    refine (dist_triangle _ (F j a) _).trans ?_
    have hh : dist (F j a) (c j p).val < δ/4 := hc j p
    linarith only [hclose j,hh]
  rw [he] at hi
  refine (dist_triangle_right _ _ (c j p).val).trans ?_
  linarith only [hi,hj]

end ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
end
