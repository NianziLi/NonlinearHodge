import ComplexFiberBundle.Geometry.HodgeVariation.BarTest

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {U : Set ℂ} {f g f' g' : ℂ → ℂ}

/-- Changing either representative on a null subset of the domain has no effect. -/
theorem WeakBar.congr (h : WeakBar U f g)
    (hf : f =ᵐ[volume.restrict U] f') (hg : g =ᵐ[volume.restrict U] g') :
    WeakBar U f' g' := by
  intro φ hφ hc hs
  have ht : BarTest U φ := ⟨hφ,hc,hs⟩
  refine Eq.trans (integral_congr_ae ?_) (h φ hφ hc hs)
  filter_upwards [ae_imp_of_ae_restrict hf,ae_imp_of_ae_restrict hg] with x hx hy
  by_cases hu : x ∈ U
  · rw [hx hu,hy hu]
  · rw [image_eq_zero_of_notMem_tsupport (fun hm => hu (ht.bar.sub hm)),
      image_eq_zero_of_notMem_tsupport (fun hm => hu (hs hm))]
    simp

private theorem barTest_integrable (h : BarTest U f) : Integrable f volume :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.compact

/-- The distributional equation agrees pointwise with the classical equation
on its open domain, without global regularity or global growth conditions. -/
theorem WeakBar.dbar_eq (h : WeakBar U f g) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {z : ℂ} (hz : z ∈ U) :
    dbar f z = g z := by
  have hd : ContinuousOn (dbar f) U := fun x hx =>
    (continuous_dbar ((hf.contDiffAt (hU.mem_nhds hx)).of_le (by simp))).continuousWithinAt
  have hc : ContinuousOn (fun x => dbar f x - g x) U := hd.sub hg.continuousOn
  have he : (fun x => dbar f x - g x) =ᵐ[volume.restrict U] (fun _ => 0) := by
    apply (ae_restrict_iff' hU.measurableSet).mpr
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hc.locallyIntegrableOn hU.measurableSet) ?_
    intro ψ hψ hk hs
    let φ : ℂ → ℂ := fun x => ψ x
    have hs' : tsupport φ ⊆ tsupport ψ := by
      apply closure_mono
      intro x hx he
      exact hx (by simp [φ,he])
    have ht : BarTest U φ := ⟨Complex.ofRealCLM.contDiff.comp hψ,
      IsCompact.of_isClosed_subset hk (isClosed_tsupport _) hs',hs'.trans hs⟩
    have hm := ht.mul hU hf
    have hi : Integrable (fun x => f x * dbar φ x + g x * φ x) volume := by
      have h₁ := barTest_integrable (ht.bar.mul hU hf)
      have h₂ := barTest_integrable (ht.mul hU hg)
      rw [mul_comm] at h₁ h₂
      exact h₁.add h₂
    have eq : (fun x => ψ x • (dbar f x - g x)) =
        fun x => dbar (φ * f) x - (f x * dbar φ x + g x * φ x) := by
      funext x
      rw [Complex.real_smul]
      change φ x * (dbar f x - g x) = _
      by_cases hx : x ∈ U
      · change _ = dbar (fun y => φ y * f y) x - _
        rw [dbar_mul (ht.smooth.differentiable (by simp) x)
          ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
        ring
      · have a : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hy => hx (ht.sub hy))
        have b : dbar φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hy => hx (ht.bar.sub hy))
        have c : dbar (φ * f) x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hy => hx (hm.bar.sub hy))
        simp [a,b,c]
    rw [eq,integral_sub (barTest_integrable hm.bar) hi,hm.integral_zero,
      h φ ht.smooth ht.compact ht.sub,sub_zero]
  exact sub_eq_zero.mp (Measure.eqOn_open_of_ae_eq he hU hc continuousOn_const hz)

end ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
end
