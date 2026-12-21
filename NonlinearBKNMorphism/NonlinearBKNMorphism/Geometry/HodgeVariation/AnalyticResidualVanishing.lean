import NonlinearBKNMorphism.Geometry.HodgeVariation.SplitCompactRemainder
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Geometry.PeriodMaps.MovingCechOperator

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix


open scoped NNReal


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]




variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (D : X →L[ℂ] E) (T : E →L[ℂ] X)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {w : W}

variable {ι : Type*}

private theorem vanish {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
      {f g : ℂ → E} {n : ℕ} (hg : AnalyticAt ℂ g 0)
      (he : ∀ᶠ t in 𝓝 (0:ℂ), f t = (t-0)^n • g t)
      (L : ℂ → E →L[ℂ] Y) (hl : ContinuousAt L 0)
      (hp' : ∀ᶠ t in 𝓝 (0:ℂ), L t (f t) = 0) : L 0 (g 0) = 0 := by
    have h₁ : ∀ᶠ t in 𝓝[≠] (0:ℂ), L t (g t) = 0 := by
      filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
        hp'.filter_mono nhdsWithin_le_nhds] with t ht ht' ht''
      have ht₀ : t ≠ 0 := ht
      rw [ht',map_smul,sub_zero] at ht''
      exact (smul_eq_zero.mp ht'').resolve_left (pow_ne_zero _ ht₀)
    exact tendsto_nhds_unique
      ((hl.clm_apply hg.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (h₁.mono fun _ h => h.symm))

theorem vanishing_along_line {f : ℂ → E} (ha : AnalyticAt ℂ f 0)
    (A : E →L[ℂ] X) (Q : ι → ℂ → E →L[ℂ] ℂ)
    (hc : ∀ i, ContinuousAt (Q i) 0)
    (hq : ∀ i, ∀ᶠ t in 𝓝 (0:ℂ), Q i t (f t) = 0)
    (hp : ∀ᶠ t in 𝓝 (0:ℂ), A (f t) = 0)
    (hz : ∀ v, A v = 0 → (∀ i, Q i 0 v = 0) → v = 0) :
    ∀ᶠ t in 𝓝 (0:ℂ), f t = 0 := by
  by_contra hn
  obtain ⟨n,g,hg,hh,he⟩ := ha.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  exact hh (hz _ (vanish hg he (fun _ => A) continuousAt_const hp)
    (fun i => vanish hg he (Q i) (hc i) (hq i)))

/-- If the scalar compatibility equations at the center separate
the kernel of the projection, an analytic residual killed by the
moving equations and the projection must vanish as a germ. No common
neighborhood across the indexing set is required. -/
theorem analytic_residual [CompleteSpace E] {F : W → E} (ha : AnalyticAt ℂ F w)
    (A : E →L[ℂ] X) (Q : ι → W → E →L[ℂ] ℂ)
    (hc : ∀ i, ContinuousAt (Q i) w)
    (hq : ∀ i, ∀ᶠ t in 𝓝 w, Q i t (F t) = 0)
    (hp : ∀ᶠ t in 𝓝 w, A (F t) = 0)
    (hz : ∀ v, A v = 0 → (∀ i, Q i w v = 0) → v = 0) :
    ∀ᶠ t in 𝓝 w, F t = 0 := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
  filter_upwards [ball_mem_nhds w (half_pos hr)] with y hy
  let L := fun t : ℂ => w + t • (y-w)
  have hL (u : ℂ) : AnalyticAt ℂ L u :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h₀ : L 0 = w := by simp [L]
  have h₁ : L 1 = y := by simp [L]
  have hf : AnalyticOnNhd ℂ (F ∘ L) (ball (0:ℂ) 2) := by
    intro t ht
    have hb : L t ∈ ball w r := by
      rw [mem_ball,dist_eq_norm]
      change ‖w + t • (y-w) - w‖ < r
      rw [add_sub_cancel_left,norm_smul,← dist_eq_norm]
      exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp ht).le dist_nonneg).trans_lt
        (by linarith only [mem_ball.mp hy])
    exact (show AnalyticAt ℂ F (L t) from hr' hb).comp (hL t)
  have hm : Tendsto L (𝓝 0) (𝓝 w) := by
    have ht := (hL 0).continuousAt.tendsto
    rwa [h₀] at ht
  have hzero : (F ∘ L) =ᶠ[𝓝 (0:ℂ)] 0 := by
    refine vanishing_along_line (hf _ (mem_ball_self (by norm_num))) A
      (fun i => Q i ∘ L) ?_ (fun i => hm.eventually (hq i)) (hm.eventually hp) ?_
    · intro i
      have hh := hc i
      rw [← h₀] at hh
      exact hh.comp (f := L) (hL 0).continuousAt
    · simpa only [Function.comp_apply,h₀] using hz
  have he := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected (mem_ball_self (by norm_num)) hzero
  have he' : F (L 1) = 0 := he (show (1:ℂ) ∈ ball 0 2 by norm_num [mem_ball])
  rwa [h₁] at he'

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
