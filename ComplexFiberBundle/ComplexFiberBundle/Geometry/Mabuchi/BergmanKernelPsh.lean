import ComplexFiberBundle.Geometry.Mabuchi.BergmanTouch
import ComplexFiberBundle.Geometry.Mabuchi.BergmanPsh

noncomputable section
open Set Filter MeasureTheory Topology Metric
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman
set_option maxHeartbeats 2400000
variable {n : ℕ} {φ : Coord n → ℝ}

open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

theorem kernel_touch {χ : ℂ → Coord n → ℝ}
    (hs : ∀ z, ContDiffAt ℝ ∞ χ.uncurry (0,z))
    (hp : ∀ (z : Coord n) (a : ℂ) (y : Coord n), 0 ≤ leviT (fun t => χ (t * a) (z + t • y)) 0)
    {K : Set (Coord n)} (hk : IsCompact K)
    (hc : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x ∉ K, χ t x = χ 0 x)
    (he : ∃ f, HolUnit (χ 0) f) :
    ∃ g : ℂ → ℝ, ContDiffAt ℝ 2 g 0 ∧ 0 ≤ leviT g 0 ∧ g 0 = logKernel (χ 0) ∧
      ∀ᶠ t in 𝓝 (0:ℂ), g t ≤ logKernel (χ t) :=
  kernel_touch_aux hs hp hk hc he (fun _ hf => memLp_dt_slice hs hc hk hf)
    (fun _ hf => integrable_levi_slice hs hc hk hf)

theorem constantTrial (hφ : Continuous φ)
    (h : Integrable (fun z => Real.exp (-φ z)) volume) : ∃ f, HolUnit φ f := by
  refine ⟨fun _ => 1,differentiable_const _,?_,rfl⟩
  apply (memLp_two_iff_integrable_sq_norm continuous_const.aestronglyMeasurable).mpr
  have hw : Measurable (weight φ) := hφ.measurable.neg.exp
  rw [wVol,integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simpa only [ENNReal.toReal_ofReal (weight_pos φ _).le,norm_one,one_pow,
    smul_eq_mul,mul_one] using! (show Integrable (weight φ) volume from h)

def GoodWeight (χ : StripPoint n → Coord n → ℝ) (p : StripPoint n) : Prop :=
  (∀ z, ContDiffAt ℝ ∞ χ.uncurry (p,z)) ∧
  (∃ K : Set (Coord n), IsCompact K ∧ ∀ᶠ q in 𝓝 p, ∀ x ∉ K, χ q x = χ p x) ∧
  Integrable (fun z => Real.exp (-χ p z)) volume ∧
  ∀ (a b : ℝ) (v w : Coord n) (d : ℂ) (y : Coord n), 0 ≤ leviT
    (fun t : ℂ => χ (p.1+(t*d).re*a+(t*d).im*b,p.2+(t*d) • v) (w+t • y)) 0

theorem GoodWeight.continuous {χ : StripPoint n → Coord n → ℝ} {p : StripPoint n}
    (h : GoodWeight χ p) : ContinuousAt (fun q => logKernel (χ q)) p := by
  obtain ⟨K,hK,he⟩ := h.2.1
  refine (continuousAt_of_uniform_tail (u := χ) (s := p)
    (fun z => (h.1 z).continuousAt) ?_).1
  intro ε hε
  refine ⟨K,hK,?_⟩
  filter_upwards [he] with t ht z hz
  rw [ht z hz,sub_self,abs_zero]
  exact hε.le

theorem GoodWeight.support {χ : StripPoint n → Coord n → ℝ} {p : StripPoint n}
    (h : GoodWeight χ p) (a b : ℝ) (v : Coord n) :
    ∃ g : ℂ → ℝ, ContDiffAt ℝ 2 g 0 ∧ 0 ≤ leviT g 0 ∧ g 0 = logKernel (χ p) ∧
      ∀ᶠ t in 𝓝 (0:ℂ), g t ≤ logKernel (χ (p.1+t.re*a+t.im*b,p.2+t • v)) := by
  let L : ℂ → StripPoint n := fun t => (p.1+t.re*a+t.im*b,p.2+t • v)
  have ho : L 0 = p := by simp [L]
  have hl : ContDiff ℝ ∞ L := by
    exact ((contDiff_const.add (Complex.reCLM.contDiff.mul contDiff_const)).add
      (Complex.imCLM.contDiff.mul contDiff_const)).prodMk
        (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hs : ∀ z, ContDiffAt ℝ ∞ (χ ∘ L).uncurry (0,z) := by
    intro z
    have hi : ContDiffAt ℝ ∞ χ.uncurry (L 0,z) := by rw [ho]; exact h.1 z
    exact hi.comp (0,z) ((hl.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have ht : Tendsto L (𝓝 0) (𝓝 p) := ho ▸ hl.continuous.tendsto 0
  obtain ⟨K,hK,he⟩ := h.2.1
  have hc : ∀ᶠ t in 𝓝 (0:ℂ), ∀ x ∉ K, (χ ∘ L) t x = (χ ∘ L) 0 x := by
    simp only [Function.comp_apply,ho]
    exact ht.eventually he
  have hg : ∃ f, HolUnit ((χ ∘ L) 0) f := by
    apply constantTrial (Levi.smooth_spatial hs).continuous
    simp only [Function.comp_apply,ho]
    exact h.2.2.1
  have hr := kernel_touch hs (h.2.2.2 a b v) hK hc hg
  simp only [Function.comp_apply,ho] at hr
  exact hr

theorem psh_kernel {χ : StripPoint n → Coord n → ℝ} {K : Set (StripPoint n)}
    (hK : IsCompact K) (h : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, GoodWeight χ q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H : StripPoint n → ℝ, ∀ p ∈ K, ContDiffAt ℝ ∞ H p ∧
      |H p - logKernel (χ p)| ≤ ε ∧ ∀ a b w, 0 ≤ mixedValue 0 H p a b w :=
  psh_smooth (G := fun p => logKernel (χ p)) hK
    (fun p hp => (h p hp).mono (fun _ hq => hq.continuous))
    (fun p hp => (h p hp).mono (fun _ hq => hq.support)) ε hε

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end