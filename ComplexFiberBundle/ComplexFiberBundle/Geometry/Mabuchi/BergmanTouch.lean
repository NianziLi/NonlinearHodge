import ComplexFiberBundle.Geometry.Mabuchi.BergmanCorrection
import ComplexFiberBundle.Geometry.Mabuchi.BergmanMassVariation
import ComplexFiberBundle.Geometry.Mabuchi.BergmanKernelContinuity

noncomputable section
open Set Filter MeasureTheory Topology Metric
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman
set_option maxHeartbeats 2400000
variable {n : ℕ} {φ : Coord n → ℝ}

theorem kernel_touch_aux {χ : ℂ → Coord n → ℝ}
    (hs : ∀ z, ContDiffAt ℝ ∞ χ.uncurry (0,z))
    (hp : ∀ (z : Coord n) (a : ℂ) (y : Coord n), 0 ≤ leviT (fun t => χ (t * a) (z + t • y)) 0)
    {K : Set (Coord n)} (hk : IsCompact K)
    (hc : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x ∉ K, χ t x = χ 0 x)
    (he : ∃ f, HolUnit (χ 0) f)
    (hd : ∀ f : Coord n → ℂ, Continuous f →
      MemLp (fun z => dt (fun t => χ t z) 0 * f z) 2 (wVol (χ 0)))
    (hb : ∀ f : Coord n → ℂ, Continuous f →
      Integrable (fun z => leviT (fun t => χ t z) 0 * ‖f z‖ ^ 2) (wVol (χ 0))) :
    ∃ g : ℂ → ℝ, ContDiffAt ℝ 2 g 0 ∧ 0 ≤ leviT g 0 ∧ g 0 = logKernel (χ 0) ∧
      ∀ᶠ t in 𝓝 (0:ℂ), g t ≤ logKernel (χ t) := by
  obtain ⟨f,⟨hf,lf,h0⟩,hm,hm0⟩ := leastMass_attained (Levi.smooth_spatial hs) he
  obtain ⟨H,hH,lH,hcorr⟩ := correction hs hp hf (hd f hf.continuous) (hb f hf.continuous)
  let F : ℂ → Coord n → ℂ := fun t z => f z + t * H z
  let I := fun t => mass (χ t) (F t)
  have hi : I 0 = leastMass (χ 0) := by simpa [I,F] using hm
  have hi0 : 0 < I 0 := hi.symm ▸ hm0
  obtain ⟨hI,heq⟩ := massVariation hs hk hc hf.continuous hH.continuous lf lH
  have hneg : leviT I 0 ≤ 0 := heq.trans_le hcorr
  obtain ⟨hsup,hpos⟩ := logTouchVariation hI hi0 hneg (H 0)
  refine ⟨fun t => Real.log (‖1+t*H 0‖^2) - Real.log (I t),hsup,hpos,?_,?_⟩
  · simp [hi,logKernel]
  have hmin : ContinuousAt (fun t => leastMass (χ t)) 0 := by
    refine (continuousAt_of_uniform_tail (u := χ) (s := 0)
      (fun z => (hs z).continuousAt) ?_).2
    intro ε hε
    refine ⟨K,hk,?_⟩
    filter_upwards [hc] with t ht z hz
    rw [ht z hz,sub_self,abs_zero]
    exact hε.le
  have hn : ∀ᶠ t in 𝓝 (0:ℂ), F t 0 ≠ 0 := by
    have hct : Continuous (fun t => F t 0) := continuous_const.add (continuous_id.mul continuous_const)
    exact hct.continuousAt.eventually_ne (by simp [F,h0])
  filter_upwards [massMemLp hs hk hc hf.continuous hH.continuous lf lH,
    hmin.eventually (lt_mem_nhds hm0),hn] with t ht hL hne
  have hw : F t 0 = 1 + t*H 0 := by simp [F,h0]
  rw [← hw]
  exact trial_log_le hL (hf.add (hH.const_mul t)) ht hne

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end