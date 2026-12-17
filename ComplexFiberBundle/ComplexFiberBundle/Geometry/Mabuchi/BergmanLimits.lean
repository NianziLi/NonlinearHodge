import ComplexFiberBundle.Geometry.Mabuchi.BergmanTail
import ComplexFiberBundle.Geometry.Mabuchi.BergmanInside
import ComplexFiberBundle.Geometry.Mabuchi.BergmanTrial
import ComplexFiberBundle.Geometry.Mabuchi.BergmanRadial
import ComplexFiberBundle.Geometry.Mabuchi.BergmanKernel

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {R c B M : ℝ} {P : ℕ → Coord n → ℂ}
    {χ : ℕ → Coord n → ℝ} {H : Coord n → ℝ}

theorem pointwise_inside (hR : 0 < R)
    (hu : ∀ r : ℝ, 0 < r → r < R → TendstoUniformlyOn
      (fun (N : ℕ) w => (N:ℝ)^2*c+(P N w).re-χ N w) (fun w => -H w) atTop (disk n r)) :
    ∀ w ∈ disk n R, Tendsto (fun N : ℕ => (N:ℝ)^2*c+(P N w).re-χ N w) atTop
      (𝓝 (-H w)) := by
  intro w hw
  have hw' : Real.sqrt (radiusSq w) < R := (Real.sqrt_lt' hR).mpr hw
  obtain ⟨r,hr,hr'⟩ := exists_between hw'
  have h₀ := (Real.sqrt_nonneg (radiusSq w)).trans_lt hr
  exact (hu r h₀ hr').tendsto_at (show w ∈ disk n r from (Real.sqrt_lt' h₀).mp hr)

theorem kernel_reciprocal {I : ℝ}
    (h : Tendsto (fun N : ℕ => Real.exp ((N:ℝ)^2*c) * leastMass (χ N)) atTop (𝓝 I))
    (hI : 0 < I) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun N : ℕ => Real.exp ((logKernel (χ N) + Real.log C) - (N:ℝ)^2*c))
      atTop (𝓝 (C/I)) := by
  have ht := (tendsto_const_nhds (x := C)).div h hI.ne'
  refine ht.congr' ?_
  filter_upwards [h.eventually (lt_mem_nhds hI)] with N hN
  have hp : 0 < leastMass (χ N) := pos_of_mul_pos_right hN (Real.exp_pos _).le
  change C / (Real.exp ((N:ℝ)^2*c) * leastMass (χ N)) = _
  rw [logKernel,Real.exp_sub,Real.exp_add,Real.exp_neg,Real.exp_log hp,Real.exp_log hC]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem disk_exp_pos (hR : 0 < R) (hH : Continuous H) :
    0 < ∫ w in disk n R, Real.exp (-H w) := by
  have hI : IntegrableOn (fun w => Real.exp (-H w)) (disk n R) :=
    (hH.neg.rexp.continuousOn.integrableOn_compact
      (isBounded_disk n R).isCompact_closure).mono_set subset_closure
  have hn : 0 ≤ᵐ[volume.restrict (disk n R)] (fun w => Real.exp (-H w)) :=
    Eventually.of_forall fun _ => (Real.exp_pos _).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hn hI]
  exact (volume_disk_pos n hR).trans_le
    (measure_mono (fun w hw => ⟨(Real.exp_pos _).ne',hw⟩))

/-- The normalized minimal mass is squeezed between the interior
rotation bounds and the total mass of the entire trial sections. -/
theorem normalized_mass_limit
    (hR : 1 ≤ R) (hP : ∀ N, Differentiable ℂ (P N)) (h0 : ∀ N, P N 0 = 0)
    (hχ : ∀ᶠ N : ℕ in atTop, Continuous (χ N))
    (hl : ∀ᶠ N : ℕ in atTop, ∀ w, (N : ℝ)^4 * (radiusSq w - R^2) ≤ χ N w)
    (hb : ∀ᶠ N : ℕ in atTop, ∀ w, ‖P N w‖ ≤ B*((N:ℝ)*‖w‖+‖w‖^2))
    (hm : ∀ᶠ N : ℕ in atTop, ∀ w ∈ closedBall (0 : Coord n) (R+2),
      (N:ℝ)^2*c+(P N w).re-χ N w ≤ M)
    (hH : Continuous H) (hi : ∀ α : ℂ, ‖α‖ = 1 → ∀ z, H (α • z) = H z)
    (hu : ∀ r : ℝ, 0 < r → r < R → TendstoUniformlyOn
      (fun (N : ℕ) w => (N:ℝ)^2*c+(P N w).re-χ N w) (fun w => -H w) atTop (disk n r)) :
    Tendsto (fun N : ℕ => Real.exp ((N:ℝ)^2*c) * leastMass (χ N)) atTop
      (𝓝 (∫ w in disk n R, Real.exp (-H w))) := by
  have hR' : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨hint,ht⟩ := tail_integral_limit hR (fun N => (hP N).continuous) hχ hl hb hm
    (pointwise_inside hR' hu)
  have htst : ∀ᶠ N : ℕ in atTop, Real.exp ((N:ℝ)^2*c) * leastMass (χ N) ≤
      (∫ w, Real.exp ((N:ℝ)^2*c+(P N w).re-χ N w)) ∧ ∃ f, HolUnit (χ N) f := by
    filter_upwards [hχ,hint] with N h₁ h₂
    exact trial_upper h₁ (hP N) (h0 N) _ h₂
  have hex : ∀ᶠ N : ℕ in atTop, ∃ f, HolUnit (χ N) f := htst.mono fun _ h => h.2
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb' => ?_⟩
  · obtain ⟨a',haa,ha'⟩ := exists_between ha
    exact (inside_lower hR' hP h0 hH hi hχ hex hu ha').mono fun _ h => haa.trans_le h
  · filter_upwards [htst,ht.eventually (gt_mem_nhds hb')] with N h₁ h₂
    exact h₁.1.trans_lt h₂

/-- After subtracting the quadratic rate and including the normalization
constant, the kernel converges to the reciprocal weighted disk integral. -/
theorem kernel_limit
    (hR : 1 ≤ R) (hP : ∀ N, Differentiable ℂ (P N)) (h0 : ∀ N, P N 0 = 0)
    (hχ : ∀ᶠ N : ℕ in atTop, Continuous (χ N))
    (hl : ∀ᶠ N : ℕ in atTop, ∀ w, (N : ℝ)^4 * (radiusSq w - R^2) ≤ χ N w)
    (hb : ∀ᶠ N : ℕ in atTop, ∀ w, ‖P N w‖ ≤ B*((N:ℝ)*‖w‖+‖w‖^2))
    (hm : ∀ᶠ N : ℕ in atTop, ∀ w ∈ closedBall (0 : Coord n) (R+2),
      (N:ℝ)^2*c+(P N w).re-χ N w ≤ M)
    (hH : Continuous H) (hi : ∀ α : ℂ, ‖α‖ = 1 → ∀ z, H (α • z) = H z)
    (hu : ∀ r : ℝ, 0 < r → r < R → TendstoUniformlyOn
      (fun (N : ℕ) w => (N:ℝ)^2*c+(P N w).re-χ N w) (fun w => -H w) atTop (disk n r))
    {C : ℝ} (hC : 0 < C) :
    Tendsto (fun N : ℕ => Real.exp ((logKernel (χ N) + Real.log C) - (N:ℝ)^2*c))
      atTop (𝓝 (C / (∫ w in disk n R, Real.exp (-H w)))) :=
  kernel_reciprocal (normalized_mass_limit hR hP h0 hχ hl hb hm hH hi hu)
    (disk_exp_pos (zero_lt_one.trans_le hR) hH) hC

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
