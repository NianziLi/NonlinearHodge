import Mathlib

/-! Local power coordinates for a nonconstant analytic germ on a curve. -/

noncomputable section
open Set Filter Topology

namespace NonlinearBKNMorphism.Subexamples.MultiSection.Euler

variable {f : ℂ → ℂ} {p : ℂ}

private theorem root {n : ℕ} (hn : 0 < n) (hf : AnalyticAt ℂ f p) (hp : f p ≠ 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h p ∧ h p ≠ 0 ∧ ∀ᶠ z in 𝓝 p, h z ^ n = f z := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (f p) hn
  have h₀ : a ≠ 0 := by
    intro he
    rw [he, zero_pow hn.ne'] at ha
    exact hp ha.symm
  let g := fun z : ℂ => z ^ n
  have hg : AnalyticAt ℂ g a := analyticAt_id.pow _
  have hd : deriv g a ≠ 0 := by
    simp [g, h₀, hn.ne']
  let b := hg.hasStrictDerivAt.localInverse _ _ _ hd
  have hb : AnalyticAt ℂ b (f p) := by rw [← ha]; exact hg.analyticAt_localInverse hd
  have he : ∀ᶠ w in 𝓝 (f p), b w ^ n = w := by
    rw [← ha]
    exact hg.hasStrictDerivAt.eventually_right_inverse hd
  refine ⟨b ∘ f, hb.comp hf, ?_, hf.continuousAt.tendsto.eventually he⟩
  intro h
  have h' := he.self_of_nhds
  rw [show b (f p) = 0 from h, zero_pow hn.ne'] at h'
  exact hp h'.symm

/-- The analytic germ is the power of a local analytic coordinate centered
at its zero. No ramification order or choice of root is part of the input. -/
theorem normal_form (hf : AnalyticAt ℂ f p) (hz : f p = 0)
    (hn : ¬ ∀ᶠ z in 𝓝 p, f z = 0) :
    ∃ (n : ℕ) (e : OpenPartialHomeomorph ℂ ℂ), 0 < n ∧ p ∈ e.source ∧ e p = 0 ∧
      AnalyticAt ℂ e p ∧ AnalyticAt ℂ e.symm 0 ∧ ∀ᶠ z in 𝓝 p, f z = (e z) ^ n := by
  obtain ⟨n,g,hg,h₀,he⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  have hn' : 0 < n := by
    by_contra! h
    exact h₀ (by simpa [hz, Nat.eq_zero_of_le_zero h] using he.self_of_nhds.symm)
  obtain ⟨h,hh,hh₀,he'⟩ := root hn' hg h₀
  let k := fun z => (z - p) * h z
  have hk : AnalyticAt ℂ k p := (analyticAt_id.sub analyticAt_const).mul hh
  have hd : deriv k p ≠ 0 := by
    have H := ((hasDerivAt_id' p).sub_const p).mul hh.differentiableAt.hasDerivAt
    change deriv ((fun z => z - p) * h) p ≠ 0
    rw [H.deriv]
    simpa using hh₀
  let e := (hk.hasStrictDerivAt.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph _
  have hp : p ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have hz' : e p = 0 := by change k p = 0; simp [k]
  refine ⟨n, e, hn', hp, hz', hk, ?_, ?_⟩
  · rw [← hz']
    exact hk.analyticAt_localInverse hd
  · filter_upwards [he,he'] with z heq hr
    change f z = ((z - p) * h z) ^ n
    rw [mul_pow, hr, heq, smul_eq_mul]

end NonlinearBKNMorphism.Subexamples.MultiSection.Euler
