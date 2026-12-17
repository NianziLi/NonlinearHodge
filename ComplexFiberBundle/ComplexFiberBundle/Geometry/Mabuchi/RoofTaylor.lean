import ComplexFiberBundle.Geometry.Mabuchi.RoofDyadic

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff NNReal
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalRoof

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {K r : ℝ}

namespace QuadraticBound

variable (h : QuadraticBound f x K r) (hr : 0 < r)
include h hr

/-- The dyadic limit is additive and continuous. Its uniform error
estimate identifies it as the Fréchet derivative. -/
theorem taylor (hf : ContinuousAt f x) :
    DifferentiableAt ℝ f x ∧
      ∀ v, ‖v‖ < r → |f (x+v) - f x - fderiv ℝ f x v| ≤ K*‖v‖^2/2 := by
  choose a ha using h.slope_limit hr
  have hzero : a 0 = 0 := by
    have hz : Tendsto (slopeSeq f x 0) atTop (𝓝 0) := by
      have h : slopeSeq f x 0 = fun _ => 0 := by ext; simp [slopeSeq]
      rw [h]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (ha _) hz
  have hadd (u v : E) : a (u+v) = a u + a v := by
    let p := (2:ℝ)⁻¹ • (u+v)
    let q := (2:ℝ)⁻¹ • (u-v)
    have hp : p + p = u + v := by
      rw [← two_smul ℝ,show p = (2:ℝ)⁻¹ • (u+v) from rfl,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
    have hu : p + q = u := by
      rw [show p = (2:ℝ)⁻¹ • (u+v) from rfl,show q = (2:ℝ)⁻¹ • (u-v) from rfl,← smul_add,
        show u+v+(u-v) = (2:ℝ) • u by rw [two_smul];abel,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
    have hv : p - q = v := by
      rw [show p = (2:ℝ)⁻¹ • (u+v) from rfl,show q = (2:ℝ)⁻¹ • (u-v) from rfl,← smul_sub,
        show u+v-(u-v) = (2:ℝ) • v by rw [two_smul];abel,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
    have h₁ := h.slope_additive hr a ha p p
    have h₂ := h.slope_additive hr a ha p q
    rw [hp,sub_self,hzero] at h₁
    rw [hu,hv] at h₂
    linarith only [h₁,h₂]
  let A : E →+ ℝ := ⟨⟨a,hzero⟩,hadd⟩
  have hrest (v : E) (hv : ‖v‖ < r) : |f (x+v) - f x - A v| ≤ K*‖v‖^2/2 :=
    h.slope_error hv (ha v)
  have hsmall : ∀ᶠ v : E in 𝓝 0, ‖v‖ < r :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by rwa [norm_zero] : ‖(0:E)‖ < r))
  have hc : Continuous A := by
    have ht : Tendsto (fun v : E => f (x+v) - f x) (𝓝 0) (𝓝 0) := by
      have ht' : Tendsto (fun v : E => x+v) (𝓝 0) (𝓝 x) := by
        simpa using (tendsto_const_nhds (x := x)).add (show Tendsto (fun x : E => x) (𝓝 0) (𝓝 0) from tendsto_id)
      simpa using (hf.tendsto.comp ht').sub_const (f x)
    have he : Tendsto (fun v : E => K*‖v‖^2/2) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun v : E => K*‖v‖^2/2) by fun_prop).tendsto 0
    apply continuous_of_tendsto_nhds_zero A
    have hm : Tendsto (fun v => f (x+v) - f x - A v) (𝓝 0) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ he
      exact hsmall.mono fun v hv => by rw [Real.norm_eq_abs]; exact hrest v hv
    simpa only [sub_sub_cancel,sub_zero] using ht.sub hm
  let L := A.toRealLinearMap hc
  have hL : HasFDerivAt f L x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
    intro ε hε
    have ht : Tendsto (fun v : E => K*‖v‖/2) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun v : E => K*‖v‖/2) by fun_prop).tendsto 0
    filter_upwards [hsmall,ht.eventually (gt_mem_nhds hε)] with v hv hε'
    rw [Real.norm_eq_abs]
    exact (hrest v hv).trans (by
      rw [show K*‖v‖^2/2 = K*‖v‖/2 * ‖v‖ by ring]
      exact mul_le_mul_of_nonneg_right hε'.le (norm_nonneg _))
  rw [hL.fderiv]
  exact ⟨hL.differentiableAt,hrest⟩

end QuadraticBound
end ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
end
