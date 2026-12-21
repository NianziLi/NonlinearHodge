import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import NonlinearBKNMorphism.Geometry.Correspondence.CircleDefect
import NonlinearBKNMorphism.Geometry.Correspondence.SmoothAverages

/-!
# Local integral error for a rotation-invariant averaging kernel

A rotation preserves every additive Haar measure because it preserves
the unit ball. Averaging the circle estimate against a kernel supported
in the ball of radius `r/2` gives the constant `r`.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open MeasureTheory MeasureTheory.Measure Set Filter Vanishing.Scalar TopologicalSpace Metric
open scoped Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

local instance : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E
local instance : ProperSpace E := FiniteDimensional.proper ℝ E

local notation "τ" => (2 * Real.pi)
private theorem two_pi_pos : 0 < τ := by positivity

/-- A unit complex rotation preserves any normalization of additive Haar
measure. No inner product is required on the model space. -/
theorem integral_unit_rotation (μ : Measure E) [μ.IsAddHaarMeasure] (u : ℂ) (hu : ‖u‖ = 1)
    (f : E → ℂ) : (∫ w, f (u • w) ∂μ) = ∫ w, f w ∂μ := by
  have h₀ : u ≠ 0 := fun h => by simp [h] at hu
  let e := LinearEquiv.smulOfNeZero ℂ E u h₀
  let D : PositiveCompacts E := ⟨⟨closedBall 0 1, isCompact_closedBall _ _⟩,
    ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ one_pos)⟩⟩
  have he : MeasurableEmbedding e := e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hd : e ⁻¹' (D : Set E) = D := by
    ext w
    change u • w ∈ closedBall (0 : E) 1 ↔ w ∈ closedBall (0 : E) 1
    simp only [mem_closedBall, dist_zero_right, norm_smul, hu, one_mul]
  have eq : μ.map e = μ := by
    calc
      _ = (μ.map e) D • addHaarMeasure D := addHaarMeasure_unique _ D
      _ = μ D • addHaarMeasure D := by rw [Measure.map_apply he.measurable
        D.isCompact.measurableSet, hd]
      _ = μ := (addHaarMeasure_unique μ D).symm
  exact (show MeasurePreserving e μ μ from ⟨he.measurable, eq⟩).integral_comp he f

namespace AveragingKernel

variable {r : ℝ} (k : AveragingKernel μ r)

local notation "B" => (closedBall (0 : E) (r / 2))

omit [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem mass_ball : (∫ w in B, k.φ w ∂μ) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => k.eq_zero hw)]
  exact k.mass

private theorem rotate_avg (g : E → ℂ) (x : E) (θ : ℝ) :
    (∫ w in B, k.φ w • g (x + Complex.exp (θ * Complex.I) • w) ∂μ) = k.avg g x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by rw [k.eq_zero hw, zero_smul])]
  have hu := Complex.norm_exp_ofReal_mul_I θ
  have he := integral_unit_rotation μ _ hu (fun w => k.φ w • g (x + w))
  simp only [k.rotation _ hu] at he
  exact he

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E]
    [BorelSpace E] in
private theorem rot_mem {K : Set E} (hr : 0 < r) {x w : E} (hx : x ∈ K) (hw : w ∈ B)
    (θ : ℝ) : x + Complex.exp (θ * Complex.I) • w ∈ K + closedBall 0 r := by
  apply add_mem_add hx
  rw [mem_closedBall, dist_zero_right, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (mem_closedBall_zero_iff.mp hw).trans (half_le_self hr.le)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem circle_cont {g : E → ℂ} {K : Set E} (hK : IsCompact K) (hr : 0 < r)
    (h : ∀ x ∈ K + closedBall 0 r, ContDiffAt ℝ 1 g x) :
    ContinuousOn (fun z : E × E => circleMean g z.1 z.2 1) (K ×ˢ B) := by
  let F (z : E × E) (θ : ℝ) := g (z.1 + Complex.exp (θ * Complex.I) • z.2)
  have hc : ContinuousOn g (K + closedBall 0 r) :=
    fun _ hx => (h _ hx).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := (hK.add (isCompact_closedBall _ _)).exists_bound_of_continuousOn hc
  have hd (z : E × E) (hz : z ∈ K ×ˢ B) : Continuous (F z) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    exact (h _ (rot_mem hr hz.1 hz.2 θ)).continuousAt.comp
      (f := fun t : ℝ => z.1 + Complex.exp (t * Complex.I) • z.2) (by fun_prop)
  have hθ (θ : ℝ) : ContinuousOn (fun z => F z θ) (K ×ˢ B) := by
    exact hc.comp (f := fun z : E × E => z.1 + Complex.exp (θ * Complex.I) • z.2)
      (by fun_prop) (fun _ hz => rot_mem hr hz.1 hz.2 θ)
  simp only [circleMean, one_smul, intervalIntegral.integral_of_le two_pi_pos.le,
    ← integral_Icc_eq_integral_Ioc]
  apply continuousOn_of_dominated (F := F) (bound := fun _ => M)
  · exact fun z hz => (hd z hz).aestronglyMeasurable
  · exact fun z hz => Eventually.of_forall fun θ => hM _ (rot_mem hr hz.1 hz.2 θ)
  · exact integrable_const M
  · exact Eventually.of_forall hθ

private theorem circle_avg {g : E → ℂ} {K : Set E} (hr : 0 < r)
    (h : ∀ x ∈ K + closedBall 0 r, ContDiffAt ℝ 1 g x) {x : E} (hx : x ∈ K) :
    (∫ w in B, k.φ w • circleMean g x w 1 ∂μ) = τ • k.avg g x := by
  let F (w : E) (θ : ℝ) := k.φ w • g (x + Complex.exp (θ * Complex.I) • w)
  have hc : ContinuousOn (Function.uncurry F) (B ×ˢ Icc (0 : ℝ) τ) := by
    intro z hz
    have ha : Continuous (fun z : E × ℝ => x + Complex.exp (z.2 * Complex.I) • z.1) := by
      fun_prop
    have hd := (h _ (rot_mem hr hx hz.1 z.2)).continuousAt.comp
      (f := fun z : E × ℝ => x + Complex.exp (z.2 * Complex.I) • z.1) ha.continuousAt
    exact ((k.smooth.continuous.comp continuous_fst).continuousAt.smul hd).continuousWithinAt
  have hi : Integrable (Function.uncurry F) ((μ.restrict B).prod
      (volume.restrict (Icc (0 : ℝ) τ))) := by
    rw [Measure.prod_restrict]
    exact hc.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)
  simp only [circleMean, one_smul, intervalIntegral.integral_of_le two_pi_pos.le,
    ← integral_Icc_eq_integral_Ioc, ← integral_smul]
  change (∫ w in B, ∫ θ in Icc (0 : ℝ) τ, F w θ ∂volume ∂μ) = _
  rw [integral_integral_swap hi]
  have he (θ : ℝ) : (∫ w in B, F w θ ∂μ) = k.avg g x := k.rotate_avg g x θ
  simp only [he, setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left two_pi_pos.le]

/-- The local integral error of the normalized convolution is bounded
using only the complex-antilinear part of the real differential. -/
theorem avg_defect_bound (g : E → ℂ) {K : Set E} (hK : IsCompact K) (hr : 0 < r)
    (h : ∀ x ∈ K + closedBall 0 r, ContDiffAt ℝ 1 g x) :
    (∫ x in K, ‖k.avg g x - g x‖ ∂μ) ≤
      r * ∫ x in K + closedBall 0 r, ‖barPart (fderiv ℝ g x)‖ ∂μ := by
  let F (x w : E) := k.φ w • (circleMean g x w 1 - τ • g x)
  let Z := ∫ x in K + closedBall 0 r, ‖barPart (fderiv ℝ g x)‖ ∂μ
  have hZ : 0 ≤ Z := integral_nonneg fun _ => norm_nonneg _
  have hc := circle_cont hK hr h
  have hg : ContinuousOn g K := by
    intro x hx
    have hm : x ∈ K + closedBall 0 r := by
      simpa only [add_zero] using add_mem_add hx (show (0 : E) ∈ closedBall (0 : E) r from mem_closedBall_self hr.le)
    exact (h _ hm).continuousAt.continuousWithinAt
  have hf : ContinuousOn (Function.uncurry F) (K ×ˢ B) := by
    have h₁ := hg.comp (f := (Prod.fst : E × E → E)) continuous_fst.continuousOn
      (show MapsTo Prod.fst (K ×ˢ B) K from fun _ hz => hz.1)
    exact (k.smooth.continuous.comp continuous_snd).continuousOn.smul
      (hc.sub ((continuousOn_const (c := τ)).smul h₁))
  have hi : IntegrableOn k.φ B μ :=
    k.smooth.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have he (x : E) (hx : x ∈ K) :
      (∫ w in B, F x w ∂μ) = τ • (k.avg g x - g x) := by
    have ha : IntegrableOn (fun w => k.φ w • circleMean g x w 1) B μ := by
      have h₁ : ContinuousOn (fun w => circleMean g x w 1) B :=
        hc.comp (f := fun w => (x,w)) (by fun_prop) (fun _ hw => ⟨hx,hw⟩)
      exact (k.smooth.continuous.continuousOn.smul h₁).integrableOn_compact
        (isCompact_closedBall _ _)
    simp only [F, smul_sub]
    rw [integral_sub ha (hi.smul_const _), k.circle_avg hr h hx, integral_smul_const,
      k.mass_ball, one_smul]
  have h₁ : (∫ x in K, ‖∫ w in B, F x w ∂μ‖ ∂μ) =
      τ * ∫ x in K, ‖k.avg g x - g x‖ ∂μ := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun hK.measurableSet
    intro x hx
    simp only [he x hx, norm_smul, Real.norm_of_nonneg two_pi_pos.le]
  apply le_of_mul_le_mul_left _ two_pi_pos
  rw [← h₁]
  apply (compact_integral_norm_le μ μ hK (isCompact_closedBall _ _) F hf).trans
  refine le_trans (b := ∫ w in B, k.φ w * (τ * (r * Z)) ∂μ) ?_ ?_
  · apply integral_mono_of_nonneg (Eventually.of_forall fun w =>
      integral_nonneg fun _ => norm_nonneg _) (hi.mul_const _)
    filter_upwards [ae_restrict_mem (μ := μ) measurableSet_closedBall] with w hw
    have hw' := mem_closedBall_zero_iff.mp hw
    simp only [F, norm_smul, Real.norm_of_nonneg (k.nonneg w), integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (k.nonneg w)
    apply (circle_defect_bound μ g hK (hw'.trans (half_le_self hr.le)) h).trans
    change 4 * Real.pi * ‖w‖ * Z ≤ τ * (r * Z)
    calc
      _ ≤ 4 * Real.pi * (r / 2) * Z := by gcongr
      _ = _ := by ring
  · rw [integral_mul_const, k.mass_ball, one_mul]

end AveragingKernel
end NonlinearBKNMorphism.ProjectiveMonodromy
