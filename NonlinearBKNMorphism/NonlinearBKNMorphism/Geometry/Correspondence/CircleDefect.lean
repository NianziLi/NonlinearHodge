import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import NonlinearBKNMorphism.Analysis.Vanishing.ScalarEnergy

/-!
# Circle averages and the antiholomorphic derivative

Integrate the radial derivative on each ray. At a positive radius the
integrated angular derivative vanishes by periodicity. Adding it to the
radial derivative leaves twice the complex-antilinear part. Translation
invariance then gives a local integral bound with an explicit constant.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open MeasureTheory MeasureTheory.Measure Set Filter Vanishing.Scalar
open scoped Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E]

local notation "τ" => (2 * Real.pi)

private theorem tau_pos : 0 < τ := by positivity

/-- Unnormalized circle integral in the complex line spanned by `w`. -/
def circleMean (g : E → ℂ) (y w : E) (t : ℝ) :=
  ∫ θ in (0 : ℝ)..τ, g (y + t • (Complex.exp (θ * Complex.I) • w))

private def ray (w : E) (θ : ℝ) := Complex.exp (θ * Complex.I) • w

private theorem ray_diff (w : E) (θ : ℝ) :
    HasDerivAt (ray w) (Complex.I • ray w θ) θ := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have d := ((h.mul_const Complex.I).cexp).smul_const w
  unfold ray
  simpa only [one_mul, mul_comm (Complex.exp _) Complex.I, smul_smul] using d

private theorem ray_cont (w : E) : Continuous (ray w) :=
  continuous_iff_continuousAt.mpr fun θ => (ray_diff w θ).continuousAt

private theorem angular_zero (g : E → ℂ) (y w : E) (t : ℝ) (ht : 0 < t)
    (h : ∀ θ : ℝ, ContDiffAt ℝ 1 g (y + t • ray w θ)) :
    (∫ θ in (0 : ℝ)..τ, fderiv ℝ g (y + t • ray w θ) (Complex.I • ray w θ)) = 0 := by
  let c (θ : ℝ) := y + t • ray w θ
  let f (θ : ℝ) := fderiv ℝ g (c θ) (Complex.I • ray w θ)
  have hc : Continuous c := continuous_const.add (continuous_const.smul (ray_cont w))
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    have hd : ContinuousAt (fun u => fderiv ℝ g (c u)) θ :=
      ((h θ).continuousAt_fderiv one_ne_zero).comp (f := c) hc.continuousAt
    exact hd.clm_apply (continuous_const.smul (ray_cont w)).continuousAt
  have hd (θ : ℝ) : HasDerivAt (g ∘ c) (t • f θ) θ := by
    have dc : HasDerivAt c (t • (Complex.I • ray w θ)) θ :=
      ((ray_diff w θ).const_smul t).const_add y
    have H : DifferentiableAt ℝ g (c θ) := (h θ).differentiableAt one_ne_zero
    simpa only [map_smul] using H.hasFDerivAt.comp_hasDerivAt θ dc
  have hj := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := τ) (fun θ _ => hd θ)
    (((continuous_const (y := t)).smul hf).intervalIntegrable _ _)
  have he : c τ = c 0 := by
    simp [c, ray, Complex.exp_two_pi_mul_I]
  rw [intervalIntegral.integral_smul, Function.comp_apply, Function.comp_apply,
    he, sub_self] at hj
  exact (smul_eq_zero.mp hj).resolve_left ht.ne'

private theorem angular_defect (g : E → ℂ) (y w : E) (t : ℝ) (ht : 0 < t)
    (h : ∀ θ : ℝ, ContDiffAt ℝ 1 g (y + t • ray w θ)) :
    (∫ θ in (0 : ℝ)..τ, fderiv ℝ g (y + t • ray w θ) (ray w θ)) =
      ∫ θ in (0 : ℝ)..τ, 2 * barPart (fderiv ℝ g (y + t • ray w θ)) (ray w θ) := by
  let L (θ : ℝ) := fderiv ℝ g (y + t • ray w θ)
  have hL : Continuous L := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    exact ((h θ).continuousAt_fderiv one_ne_zero).comp
      (f := fun u => y + t • ray w u) (continuous_const.add
        (continuous_const.smul (ray_cont w))).continuousAt
  have hc := hL.clm_apply (ray_cont w)
  have hs := hL.clm_apply ((continuous_const (y := Complex.I)).smul (ray_cont w))
  have he (θ : ℝ) : 2 * barPart (L θ) (ray w θ) =
      L θ (ray w θ) + Complex.I * L θ (Complex.I • ray w θ) := by
    rw [barPart_apply]
    ring
  change (∫ θ in (0 : ℝ)..τ, L θ (ray w θ)) =
    ∫ θ in (0 : ℝ)..τ, 2 * barPart (L θ) (ray w θ)
  simp only [he]
  have hi : IntervalIntegrable (fun θ => Complex.I * L θ (Complex.I • ray w θ))
      volume 0 τ := ((continuous_const (y := Complex.I)).mul hs).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) hi,
    intervalIntegral.integral_const_mul, show (∫ θ in (0 : ℝ)..τ,
      L θ (Complex.I • ray w θ)) = 0 from angular_zero g y w t ht h, mul_zero, add_zero]

private def rectangle := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) τ

private theorem rectangle_compact : IsCompact rectangle := isCompact_Icc.prod isCompact_Icc

private theorem rectangle_fubini (f : ℝ × ℝ → ℂ) (hf : ContinuousOn f rectangle) :
    (∫ θ in (0 : ℝ)..τ, ∫ t in (0 : ℝ)..1, f (t, θ)) =
      ∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..τ, f (t, θ) := by
  have hi : Integrable f ((volume.restrict (Icc (0 : ℝ) 1)).prod
      (volume.restrict (Icc (0 : ℝ) τ))) := by
    rw [Measure.prod_restrict]
    exact hf.integrableOn_compact rectangle_compact
  simp only [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le tau_pos.le, ← integral_Icc_eq_integral_Ioc]
  exact (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)

theorem circle_defect (g : E → ℂ) (y w : E)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ,
      ContDiffAt ℝ 1 g (y + t • (Complex.exp (θ * Complex.I) • w))) :
    circleMean g y w 1 - τ • g y =
      ∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..τ,
        2 * barPart (fderiv ℝ g (y + t • (Complex.exp (θ * Complex.I) • w)))
          (Complex.exp (θ * Complex.I) • w) := by
  let f (z : ℝ × ℝ) := fderiv ℝ g (y + z.1 • ray w z.2) (ray w z.2)
  have hc : ContinuousOn f rectangle := by
    intro z hz
    have hv : Continuous (fun q : ℝ × ℝ => ray w q.2) := (ray_cont w).comp continuous_snd
    have ha : Continuous (fun q : ℝ × ℝ => y + q.1 • ray w q.2) :=
      continuous_const.add (continuous_fst.smul hv)
    exact ((((h z.1 hz.1 z.2).continuousAt_fderiv one_ne_zero).comp
      (f := fun q : ℝ × ℝ => y + q.1 • ray w q.2) ha.continuousAt).clm_apply
      hv.continuousAt).continuousWithinAt
  have radial (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) τ) :
      (∫ t in (0 : ℝ)..1, f (t, θ)) = g (y + (1 : ℝ) • ray w θ) - g y := by
    let c (t : ℝ) := y + t • ray w θ
    have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt (g ∘ c) (f (t, θ)) t := by
      rw [uIcc_of_le zero_le_one] at ht
      have d : HasDerivAt c (ray w θ) t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (ray w θ)).const_add y
      exact ((h t ht θ).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t d
    have hi : ContinuousOn (fun t => f (t, θ)) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,hθ⟩)
    simpa only [Function.comp_apply, c, zero_smul, add_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.intervalIntegrable
  have hi : Continuous (fun θ => g (y + (1 : ℝ) • ray w θ)) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    exact (h 1 (right_mem_Icc.mpr zero_le_one) θ).continuousAt.comp
      (f := fun u => y + (1 : ℝ) • ray w u)
      (continuous_const.add (continuous_const.smul (ray_cont w))).continuousAt
  calc
    _ = ∫ θ in (0 : ℝ)..τ, g (y + (1 : ℝ) • ray w θ) - g y := by
      rw [intervalIntegral.integral_sub (hi.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero]
      rfl
    _ = ∫ θ in (0 : ℝ)..τ, ∫ t in (0 : ℝ)..1, f (t, θ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le tau_pos.le]
      exact fun θ hθ => (radial θ hθ).symm
    _ = ∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..τ, f (t, θ) := rectangle_fubini f hc
    _ = _ := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le zero_le_one]
      exact Eventually.of_forall fun t ht => angular_defect g y w t ht.1
        (h t ⟨ht.1.le, ht.2⟩)

/-- Swap the integration on the base and a compact parameter domain
after applying the triangle inequality to a complex integral. -/
theorem compact_integral_norm_le {X Z : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Z] [T2Space Z] [MeasurableSpace X] [MeasurableSpace Z]
    [OpensMeasurableSpace (X × Z)] (μ : Measure X) (ν : Measure Z)
    [SFinite μ] [SFinite ν] [IsFiniteMeasureOnCompacts (μ.prod ν)]
    {K : Set X} {D : Set Z} (hK : IsCompact K) (hD : IsCompact D)
    (f : X → Z → ℂ) (h : ContinuousOn (Function.uncurry f) (K ×ˢ D)) :
    (∫ x in K, ‖∫ z in D, f x z ∂ν‖ ∂μ) ≤ ∫ z in D, ∫ x in K, ‖f x z‖ ∂μ ∂ν := by
  have hf : Integrable (Function.uncurry f) ((μ.restrict K).prod (ν.restrict D)) := by
    rw [Measure.prod_restrict]
    exact h.integrableOn_compact (hK.prod hD)
  exact (integral_mono hf.integral_prod_left.norm hf.norm.integral_prod_left
    (fun x => norm_integral_le_integral_norm _)).trans_eq
      (integral_integral_swap (f := fun x z => ‖f x z‖) hf.norm)

private theorem bar_continuous {g : E → ℂ} {x : E} (hx : ContDiffAt ℝ 1 g x) :
    ContinuousAt (fun z => barPart (fderiv ℝ g z)) x := by
  have hf := hx.continuousAt_fderiv one_ne_zero
  let J := (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  have hJ : ContinuousAt (fun _ : E => J) x := continuousAt_const
  exact (continuousAt_const (y := (2 : ℝ)⁻¹)).smul
    (hf.add ((continuousAt_const (y := Complex.I)).smul (hf.clm_comp hJ)))

section Estimate

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

local instance : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E
local instance : ProperSpace E := FiniteDimensional.proper ℝ E

private theorem translated_bound (g : E → ℂ) {K : Set E} (hK : IsCompact K)
    {r : ℝ} {a : E} (ha : a ∈ Metric.closedBall 0 r)
    (h : ∀ x ∈ K + Metric.closedBall 0 r, ContDiffAt ℝ 1 g x) (u : E) :
    (∫ y in K, ‖2 * barPart (fderiv ℝ g (y + a)) u‖ ∂μ) ≤
      2 * ‖u‖ * ∫ x in K + Metric.closedBall 0 r, ‖barPart (fderiv ℝ g x)‖ ∂μ := by
  let D := K + Metric.closedBall 0 r
  let b (x : E) := ‖barPart (fderiv ℝ g x)‖
  have hb : ContinuousOn b D := fun _ hx => (bar_continuous (h _ hx)).norm.continuousWithinAt
  have hi : IntegrableOn b D μ := hb.integrableOn_compact (hK.add (isCompact_closedBall _ _))
  have hm : MapsTo (fun x => x + a) K D := fun _ hx => add_mem_add hx ha
  have ht : IntegrableOn (fun y => b (y + a)) K μ :=
    (hb.comp (continuous_id.add continuous_const).continuousOn hm).integrableOn_compact hK
  have hj : (∫ y in K, b (y + a) ∂μ) ≤ ∫ x in D, b x ∂μ := by
    rw [← (measurePreserving_add_right μ a).setIntegral_image_emb
      (Homeomorph.addRight a).measurableEmbedding b K]
    exact setIntegral_mono_set hi (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun _ hx => hm.image_subset hx)
  refine le_trans (b := ∫ y in K, 2 * ‖u‖ * b (y + a) ∂μ) ?_ ?_
  · apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (ht.const_mul _)
    exact Eventually.of_forall fun x => by
      change ‖2 * barPart (fderiv ℝ g (x + a)) u‖ ≤ 2 * ‖u‖ * b (x + a)
      rw [norm_mul, Complex.norm_ofNat, mul_assoc, mul_comm ‖u‖]
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hj (by positivity)

set_option maxHeartbeats 650000 in
/-- Local integral estimate for the unnormalized mean at radius one. -/
theorem circle_defect_bound (g : E → ℂ) {K : Set E} (hK : IsCompact K)
    {r : ℝ} {w : E} (hw : ‖w‖ ≤ r)
    (h : ∀ x ∈ K + Metric.closedBall 0 r, ContDiffAt ℝ 1 g x) :
    (∫ y in K, ‖circleMean g y w 1 - τ • g y‖ ∂μ) ≤
      4 * Real.pi * ‖w‖ * ∫ x in K + Metric.closedBall 0 r, ‖barPart (fderiv ℝ g x)‖ ∂μ := by
  let ν : Measure (ℝ × ℝ) := volume.prod volume
  let a (z : ℝ × ℝ) := z.1 • ray w z.2
  let f (y : E) (z : ℝ × ℝ) := 2 * barPart (fderiv ℝ g (y + a z)) (ray w z.2)
  have norm_ray (θ : ℝ) : ‖ray w θ‖ = ‖w‖ := by
    rw [ray, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have ha (z : ℝ × ℝ) (ht : z.1 ∈ Icc (0 : ℝ) 1) : a z ∈ Metric.closedBall 0 r := by
    unfold a
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_ray,
      Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hw
  have hcont : ContinuousOn (Function.uncurry f) (K ×ˢ rectangle) := by
    have h₁ : Continuous (fun z : E × ℝ × ℝ => ray w z.2.2) :=
      (ray_cont w).comp (continuous_snd.comp continuous_snd)
    have h₂ : Continuous (fun z : E × ℝ × ℝ => z.1 + a z.2) :=
      continuous_fst.add ((continuous_fst.comp continuous_snd).smul h₁)
    intro z hz
    have hd := bar_continuous (h _ (add_mem_add hz.1 (ha z.2 hz.2.1)))
    have hc := (hd.comp (f := fun z : E × ℝ × ℝ => z.1 + a z.2) h₂.continuousAt
      ).clm_apply h₁.continuousAt
    exact ((continuousAt_const (y := (2 : ℂ))).mul hc).continuousWithinAt
  have he (y : E) (hy : y ∈ K) :
      circleMean g y w 1 - τ • g y = ∫ z in rectangle, f y z ∂ν := by
    have hi : Integrable (f y) ((volume.restrict (Icc (0 : ℝ) 1)).prod
        (volume.restrict (Icc (0 : ℝ) τ))) := by
      rw [Measure.prod_restrict]
      have hc : ContinuousOn (f y) rectangle :=
        hcont.comp (f := fun z : ℝ × ℝ => (y,z)) ((continuous_const (y := y)).prodMk continuous_id).continuousOn (fun _ hz => ⟨hy,hz⟩)
      exact hc.integrableOn_compact rectangle_compact
    rw [circle_defect g y w (fun t ht θ => h _ (add_mem_add hy (ha (t,θ) ht)))]
    simp only [intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le tau_pos.le, ← integral_Icc_eq_integral_Ioc]
    have ht := (integral_prod _ hi).symm
    rw [Measure.prod_restrict] at ht
    exact ht
  let B := ∫ x in K + Metric.closedBall 0 r, ‖barPart (fderiv ℝ g x)‖ ∂μ
  rw [setIntegral_congr_fun hK.measurableSet
    (show EqOn (fun y => ‖circleMean g y w 1 - τ • g y‖)
      (fun y => ‖∫ z in rectangle, f y z ∂ν‖) K from fun y hy => congrArg norm (he y hy))]
  apply (compact_integral_norm_le μ ν hK rectangle_compact f hcont).trans
  let _ : IsFiniteMeasure (ν.restrict rectangle) := ⟨by
    rw [Measure.restrict_apply_univ]; exact rectangle_compact.measure_lt_top⟩
  refine le_trans (b := ∫ _z in rectangle, 2 * ‖w‖ * B ∂ν) ?_ ?_
  · apply integral_mono_of_nonneg
      (Eventually.of_forall fun z => integral_nonneg fun _ => norm_nonneg _) (integrable_const _)
    filter_upwards [ae_restrict_mem (μ := ν) rectangle_compact.measurableSet] with z hz
    have h' := translated_bound μ g hK (ha z hz.1) h (ray w z.2)
    rw [norm_ray] at h'
    exact h'
  · have hv : ν.real rectangle = τ := by
      change (volume.prod volume).real (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) τ) = τ
      rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
      change volume.real (Icc (0 : ℝ) 1) * volume.real (Icc (0 : ℝ) τ) = τ
      rw [Real.volume_real_Icc, Real.volume_real_Icc, sub_zero, sub_zero,
        max_eq_left zero_le_one, max_eq_left tau_pos.le, one_mul]
    rw [setIntegral_const, hv, smul_eq_mul]
    change τ * (2 * ‖w‖ * B) ≤ 4 * Real.pi * ‖w‖ * B
    exact le_of_eq (by ring)

end Estimate
end NonlinearBKNMorphism.ProjectiveMonodromy
