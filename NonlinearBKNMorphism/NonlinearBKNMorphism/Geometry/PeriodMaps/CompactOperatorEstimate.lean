import Mathlib

noncomputable section
open Filter Topology Set
open scoped ContDiff
namespace ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {E X Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

open scoped NNReal

/-- Compactness of the lower-order term turns injectivity into a
uniform lower bound. Neither the exact image nor a complement of the
image has to be known in advance. -/
theorem compact_bound {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (L : X →L[ℂ] Z) (K : X →L[ℂ] W) (hc : IsCompactOperator K)
    (hb : ∀ u, ‖u‖ ≤ ‖L u‖ + ‖K u‖) (hi : Function.Injective L) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, ‖u‖ ≤ C * ‖L u‖ := by
  by_contra! h
  have hn (n : ℕ) : ∃ u : X, ‖u‖ = 1 ∧ ‖L u‖ ≤ 1 / ((n : ℝ) + 1) := by
    obtain ⟨x,hx⟩ := h ((n:ℝ)+1) (by positivity)
    have hp : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) hx
    refine ⟨(↑‖x‖ : ℂ)⁻¹ • x,?_,?_⟩
    · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le,inv_mul_cancel₀ hp.ne']
    · rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le,
        inv_mul_le_iff₀ hp,← mul_div_assoc,le_div_iff₀ (by positivity)]
      simpa only [mul_one,mul_comm] using hx.le
  choose v hv hsmall using hn
  obtain ⟨B,hB,hK⟩ := hc.image_closedBall_subset_compact 1
  obtain ⟨p,_,φ,hφ,hp⟩ := hB.tendsto_subseq (x := fun n => K (v n))
    (fun n => hK ⟨v n,by simp [Metric.mem_closedBall,hv],rfl⟩)
  have hz : Tendsto (fun n => L (v n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hsmall tendsto_one_div_add_atTop_nhds_zero_nat
  let R := L.prod K
  have hr : AntilipschitzWith 2 R := by
    apply R.antilipschitz_of_bound
    intro x
    change ‖x‖ ≤ (↑(2:ℝ≥0):ℝ) * ‖(L x,K x)‖
    rw [NNReal.coe_ofNat,Prod.norm_def]
    linarith [hb x,le_max_left ‖L x‖ ‖K x‖,le_max_right ‖L x‖ ‖K x‖]
  have ht : Tendsto (R ∘ (v ∘ φ)) atTop (𝓝 ((0:Z),p)) :=
    (hz.comp hφ.tendsto_atTop).prodMk_nhds hp
  obtain ⟨x,hx⟩ := (hr.isClosedEmbedding R.uniformContinuous).isClosed_range.mem_of_tendsto ht
    (Eventually.of_forall fun n => ⟨v (φ n),rfl⟩)
  rw [← hx] at ht
  have tv : Tendsto (v ∘ φ) atTop (𝓝 x) :=
    (hr.isEmbedding R.continuous).isInducing.tendsto_nhds_iff.mpr ht
  have hx0 : x = 0 := hi ((congrArg Prod.fst hx).trans (map_zero L).symm)
  have norm1 : ‖x‖ = 1 := tendsto_nhds_unique tv.norm
    (by simpa only [Function.comp_def,hv] using (tendsto_const_nhds
      (x := (1:ℝ)) (f := atTop (α := ℕ))))
  simp [hx0] at norm1

variable {L : E → X →L[ℂ] Z} {s : E}

omit [CompleteSpace X] [NormedSpace ℂ E] in
theorem stable_bound (hL : ContinuousAt L s) {C : ℝ} (hC : 0 < C)
    (h : ∀ u, ‖u‖ ≤ C * ‖L s u‖) :
    ∀ᶠ t in 𝓝 s, ∀ u, ‖u‖ ≤ 2*C * ‖L t u‖ := by
  filter_upwards [hL.eventually (Metric.ball_mem_nhds _ (show 0 < 1/(2*C) by positivity))]
    with t ht u
  have d : ‖L s - L t‖ ≤ 1/(2*C) := by
    rw [← dist_eq_norm,dist_comm]
    exact (Metric.mem_ball.mp ht).le
  have small := (le_div_iff₀ (show 0 < 2*C by positivity)).mp d
  have e : ‖L s u‖ ≤ ‖L s - L t‖ * ‖u‖ + ‖L t u‖ :=
    le_trans (norm_le_norm_sub_add _ _) (add_le_add_left ((L s - L t).le_opNorm u) _)
  linarith only [h u,mul_le_mul_of_nonneg_left e hC.le,
    mul_le_mul_of_nonneg_right small (norm_nonneg u)]

variable {g : E → Z} {u : E → X}

omit [CompleteSpace X] [NormedSpace ℂ E] in
theorem solution_continuous (hL : ContinuousAt L s) (hg : ContinuousAt g s)
    {C : ℝ} (hC : 0 < C) (h : ∀ a, ‖a‖ ≤ C * ‖L s a‖)
    (he : ∀ᶠ t in 𝓝 s, L t (u t) = g t) : ContinuousAt u s := by
  have h0 : Tendsto (fun t => 2*C * ‖g t - L t (u s)‖) (𝓝 s) (𝓝 0) := by
    have hq : ContinuousAt (fun t => 2*C * ‖g t - L t (u s)‖) s :=
      continuousAt_const.mul (hg.sub (hL.clm_apply (continuousAt_const (y := u s)))).norm
    simpa only [he.self_of_nhds, sub_self,norm_zero,mul_zero] using hq.tendsto
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ h0
  filter_upwards [he,stable_bound hL hC h] with t h₁ h₂
  simpa only [map_sub,h₁] using h₂ (u t - u s)

variable [FiniteDimensional ℂ E]

/-- Pass from differentiability in an ambient space to differentiability
in a complete linearly embedded subspace by testing difference quotients
on complex lines. -/
theorem through_closed_image (A : X →L[ℂ] Z) {C : ℝ≥0}
    (hA : AntilipschitzWith C A) (h : DifferentiableAt ℂ (A ∘ u) s) :
    DifferentiableAt ℂ u s := by
  let D := fderiv ℂ (A ∘ u) s
  have hc : IsClosed (Set.range A) := (hA.isClosedEmbedding A.uniformContinuous).isClosed_range
  have hmem (v : E) : D v ∈ LinearMap.range A.toLinearMap := by
    let a := fun t : ℂ => s + t • v
    have ha : HasDerivAt a v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add s
    have hd : HasFDerivAt (A ∘ u) D (a 0) := by
      simpa only [a,zero_smul,add_zero] using h.hasFDerivAt
    have ht := (hd.comp_hasDerivAt 0 ha).tendsto_slope_zero
    apply hc.mem_of_tendsto ht
    exact Eventually.of_forall fun t =>
      ⟨t⁻¹ • (u (a (0+t)) - u (a 0)),by simp only [map_smul,map_sub,Function.comp_apply]⟩
  let B := LinearEquiv.ofInjective A.toLinearMap hA.injective
  let R := D.codRestrict (LinearMap.range A.toLinearMap) hmem
  let G := (B.symm.toLinearMap.comp R.toLinearMap).toContinuousLinearMap
  have he : A.comp G = D := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg Subtype.val (B.apply_symm_apply (R v))
  have hi := hA.isEmbedding A.continuous
  have hfc : ContinuousAt u s := hi.isInducing.tendsto_nhds_iff.mpr h.continuousAt
  have hh : HasFDerivAt (A ∘ u) (A.comp G) s := by rw [he]; exact h.hasFDerivAt
  exact (HasFDerivAt.of_comp_of_isEmbedding hfc A.hasFDerivAt hi hh
    EventuallyEq.rfl).differentiableAt

open Asymptotics

omit [FiniteDimensional ℂ E] [CompleteSpace X] in
theorem frozen_error (hL : DifferentiableAt ℂ L s) (hu : ContinuousAt u s) :
    HasFDerivAt (fun t => (L t - L s) (u t - u s)) (0 : E →L[ℂ] Z) s := by
  rw [hasFDerivAt_iff_isLittleO]
  simp only [sub_self,zero_apply,sub_zero]
  obtain ⟨C,hC,h⟩ := hL.isBigO_sub.exists_pos
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [h.bound,hu.eventually (Metric.ball_mem_nhds _
    (show 0 < c / C by positivity))] with t ht hu'
  have d := (Metric.mem_ball.mp hu').le
  rw [dist_eq_norm] at d
  refine ((L t - L s).le_opNorm _).trans ?_
  calc
    _ ≤ (C * ‖t-s‖) * (c / C) := mul_le_mul ht d (norm_nonneg _) (by positivity)
    _ = c * ‖t-s‖ := by field_simp

/-- Operator-valued holomorphic dependence together with a lower bound
is enough for the holomorphic dependence of any local solution. The
image is allowed to vary, and no surjectivity of L is used. -/
theorem solution_differentiable (hL : DifferentiableAt ℂ L s) (hg : DifferentiableAt ℂ g s)
    {C : ℝ} (hC : 0 < C) (h : ∀ a, ‖a‖ ≤ C * ‖L s a‖)
    (he : ∀ᶠ t in 𝓝 s, L t (u t) = g t) : DifferentiableAt ℂ u s := by
  have hu := solution_continuous hL.continuousAt hg.continuousAt hC h he
  have hl : AntilipschitzWith ⟨C,hC.le⟩ (L s) := (L s).antilipschitz_of_bound h
  apply through_closed_image (L s) hl
  have h1 : DifferentiableAt ℂ (fun t => g t - (L t - L s) (u s)) s :=
    hg.sub ((hL.sub_const _).clm_apply (differentiableAt_const _))
  apply (h1.sub (frozen_error hL hu).differentiableAt).congr_of_eventuallyEq
  filter_upwards [he] with t ht
  simp only [Pi.sub_apply,Function.comp_apply,← ht,map_sub,sub_apply]
  abel

/-- Uniform estimates for the moving operator follow by perturbation
at a single center. -/
theorem stable_solution (hL : DifferentiableAt ℂ L s) (hg : DifferentiableAt ℂ g s)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (K : X →L[ℂ] W) (hc : IsCompactOperator K)
    (hb : ∀ a, ‖a‖ ≤ ‖L s a‖ + ‖K a‖) (hi : Function.Injective (L s)) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝 s, ∀ a, ‖a‖ ≤ C * ‖L t a‖) ∧
      (∀ u : E → X, (∀ᶠ t in 𝓝 s, L t (u t) = g t) → DifferentiableAt ℂ u s) := by
  obtain ⟨C,hC,h⟩ := compact_bound (L s) K hc hb hi
  exact ⟨⟨2*C,by positivity,stable_bound hL.continuousAt hC h⟩,
    fun _ he => solution_differentiable hL hg hC h he⟩

end ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
end
