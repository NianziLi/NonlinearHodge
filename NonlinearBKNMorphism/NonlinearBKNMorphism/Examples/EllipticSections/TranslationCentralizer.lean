import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.ContinuousMap.CocompactMap

/-!
# Centralizer of a nontrivial translation of the complex line

This is the analytic obstruction to realizing the translations in Example 4.21
by a faithful action of a group containing a nontrivial commuting torsion element.
-/

namespace NonlinearBKNMorphism.Examples.EllipticSections.AffineRadical

open Filter Topology Bornology

private theorem homeomorph_cobounded (h : ℂ ≃ₜ ℂ) :
    Tendsto h (cobounded ℂ) (cobounded ℂ) := by
  rw [Metric.cobounded_eq_cocompact]
  exact h.toCocompactMap.cocompact_tendsto'

/-- Inversion moves the point at infinity to the origin. A holomorphic
homeomorphism fixing zero is proper, so its conjugate by inversion is
continuous at the origin and hence holomorphic there. -/
private theorem inverted_entire (h : ℂ ≃ₜ ℂ) (hd : Differentiable ℂ h) (h0 : h 0 = 0) :
    Differentiable ℂ (fun z : ℂ => (h z⁻¹)⁻¹) := by
  have off (z : ℂ) (hz : z ≠ 0) :
      DifferentiableAt ℂ (fun z : ℂ => (h z⁻¹)⁻¹) z := by
    apply ((hd (z⁻¹)).comp z (differentiableAt_id.inv hz)).inv
    change h z⁻¹ ≠ 0
    rw [← h0]
    exact h.injective.ne (inv_ne_zero hz)
  intro z
  by_cases hz : z = 0
  · subst z
    apply AnalyticAt.differentiableAt
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with z hz using off z hz
    · rw [continuousAt_iff_punctured_nhds]
      simp only [inv_zero, h0]
      exact tendsto_inv₀_cobounded.comp
        ((homeomorph_cobounded h).comp tendsto_inv₀_nhdsNE_zero)
  · exact off z hz

/-- Every holomorphic automorphism of the affine line is affine.

For the normalized map `h(z) = f(z) - f(0)`, invert the source and target
of its inverse map to obtain `F`. At `t = 1 / h(z)` we have
`F(t) / t = h(z) / z`. As `z` goes to infinity the left-hand side tends
to the derivative of `F` at zero. Liouville thus applies to the entire
divided difference of `f`. -/
theorem affine_of_entire_inverse {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hg₁ : Function.LeftInverse g f) (hg₂ : Function.RightInverse g f) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z, f z = a * z + b := by
  let e : ℂ ≃ₜ ℂ :=
    { toFun := f
      invFun := g
      left_inv := hg₁
      right_inv := hg₂
      continuous_toFun := hf.continuous
      continuous_invFun := hg.continuous }
  let h := e.trans (Homeomorph.subRight (f 0))
  have hdef (z : ℂ) : h z = f z - f 0 := rfl
  have h0 : h 0 = 0 := sub_self _
  have hg0 : h.symm 0 = 0 := h.symm_apply_eq.mpr h0.symm
  have dh : Differentiable ℂ h.symm := hg.comp (differentiable_id.add (differentiable_const _))
  let F (t : ℂ) := (h.symm t⁻¹)⁻¹
  have dF : Differentiable ℂ F := inverted_entire h.symm dh hg0
  have cF : ContinuousAt (dslope F 0) 0 := continuousAt_dslope_same.mpr (dF 0)
  have lim : Tendsto (dslope f 0) (cocompact ℂ) (𝓝 (dslope F 0 0)) := by
    rw [← Metric.cobounded_eq_cocompact]
    apply (cF.tendsto.comp (tendsto_inv₀_cobounded.comp (homeomorph_cobounded h))).congr'
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
    have hn : h z ≠ 0 := h0 ▸ h.injective.ne hz
    change dslope F 0 (h z)⁻¹ = dslope f 0 z
    rw [dslope_of_ne F (inv_ne_zero hn), dslope_of_ne f hz, slope_def_field, slope_def_field]
    simp only [F, inv_zero, hg0, sub_zero, inv_inv, Homeomorph.symm_apply_apply,
      inv_div_inv]
    rw [hdef]
  have ds : Differentiable ℂ (dslope f 0) :=
    fun z => ((hf.analyticAt z).dslope 0).differentiableAt
  have aff (z : ℂ) : f z = dslope F 0 0 * z + f 0 := by
    have hs := sub_smul_dslope f 0 z
    rw [ds.eq_const_of_tendsto_cocompact lim, Function.const_apply, sub_zero,
      smul_eq_mul, mul_comm] at hs
    exact sub_eq_iff_eq_add.mp hs.symm
  refine ⟨_, f 0, ?_, aff⟩
  intro ha
  have h1 := aff 1
  rw [ha, zero_mul, zero_add] at h1
  exact one_ne_zero (hg₁.injective h1)

/-- A holomorphic automorphism commuting with one nontrivial translation
is itself a translation. -/
theorem translation_centralizer {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hg₁ : Function.LeftInverse g f) (hg₂ : Function.RightInverse g f)
    {b : ℂ} (hb : b ≠ 0) (ht : ∀ z, f (z + b) = f z + b) (z : ℂ) :
    f z = z + f 0 := by
  obtain ⟨a, c, _, ha⟩ := affine_of_entire_inverse hf hg hg₁ hg₂
  have h := ht 0
  rw [zero_add, ha, ha, mul_zero, zero_add, add_comm c b] at h
  have h1 : a = 1 := mul_right_cancel₀ hb ((add_right_cancel h).trans (one_mul b).symm)
  rw [ha, ha, h1, one_mul, mul_zero, zero_add]

/-- In particular the centralizer of a nonzero translation in the
holomorphic automorphism group of the affine line is torsion-free. -/
theorem translation_centralizer_torsion {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {m : ℕ} (hm : 0 < m) (hpow : f^[m] = id)
    {b : ℂ} (hb : b ≠ 0) (ht : ∀ z, f (z + b) = f z + b) : f = id := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hi : Function.LeftInverse (f^[n]) f := fun z => by
    rw [← Function.iterate_succ_apply, hpow, id_eq]
  have hj : Function.RightInverse (f^[n]) f := fun z => by
    rw [← Function.iterate_succ_apply' f n z, hpow, id_eq]
  have he (z : ℂ) : f z = z + f 0 :=
    translation_centralizer hf (hf.iterate n) hi hj hb ht z
  have iter (k : ℕ) : f^[k] 0 = (k : ℂ) * f 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', he, ih, Nat.cast_succ, add_mul, one_mul]
  have h := iter n.succ
  rw [hpow, id_eq, eq_comm, mul_eq_zero] at h
  have h0 := h.resolve_left (Nat.cast_ne_zero.mpr hm.ne')
  exact funext fun z => (he z).trans (by rw [h0, add_zero, id_eq])

end NonlinearBKNMorphism.Examples.EllipticSections.AffineRadical

