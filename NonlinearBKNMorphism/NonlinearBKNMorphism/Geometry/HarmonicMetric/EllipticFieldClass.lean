import NonlinearBKNMorphism.Geometry.HarmonicMetric.EllipticField
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Holomorphic fields on a nontrivial unitary elliptic ruling

At the two fixed sections the vertical component has a nontrivial
unitary multiplier, so it vanishes. Its quotient by the affine
coordinate then extends on both charts of the projective line.
Liouville's theorem in each variable gives the classification.
-/

noncomputable section
open Set Filter Topology Complex
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace NonlinearBKNMorphism.Polarized.Jumping.Lattice

set_option maxHeartbeats 800000

theorem projective_constant {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : ContinuousAt g 0) (he : ∀ w : ℂ, w ≠ 0 → f w = g (w⁻¹)) (w : ℂ) :
    f w = g 0 := by
  have h : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded
  apply hf.apply_eq_of_tendsto_cocompact
  apply (hg.tendsto.comp h).congr'
  filter_upwards [isCompact_singleton (x := (0:ℂ)) |>.compl_mem_cocompact] with z hz
  exact (he z hz).symm

theorem projective_linear {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (he : ∀ w : ℂ, w ≠ 0 → g (w⁻¹) = -f w / w^2) (w : ℂ) :
    f w = f 1 * w := by
  have hd : Differentiable ℂ (dslope f 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (s := univ) univ_mem).mpr
      hf.differentiableOn)
  have hg' : ContinuousAt (fun z => -dslope g 0 z) 0 :=
    (continuousAt_dslope_same.mpr (hg 0)).neg
  have h (z : ℂ) (hz : z ≠ 0) : dslope f 0 z = -dslope g 0 z⁻¹ := by
    rw [dslope_of_ne _ hz,dslope_of_ne _ (inv_ne_zero hz),slope_def_field,
      slope_def_field,hf₀,hg₀,he z hz]
    field_simp
    ring
  by_cases hw : w = 0
  · simp [hw,hf₀]
  have e := (projective_constant hd hg' h w).trans (projective_constant hd hg' h 1).symm
  rw [dslope_of_ne _ hw,dslope_of_ne _ one_ne_zero,slope_def_field,
    slope_def_field,hf₀] at e
  simpa using (div_eq_iff hw).mp (show f w / w = f 1 by simpa using e)

namespace FieldLaw

variable {u : ℂ} {F : Bool → ℂ → ℂ → Coord 2} (h : FieldLaw u F)

include h

theorem fiber_formula (hu : ‖u‖ = 1) (hn : u ≠ 1) (z w : ℂ) :
    F false z w 0 = F false z 0 0 ∧ F false z w 1 = F false z 1 1 * w := by
  have f₀ (z : ℂ) : F false z 0 1 = 0 := by
    refine vanishes (f := fun z => F false z 0 1)
      (differentiable_pi.mp (h.base false 0) 1) hu hn ?_ ?_ z
    · intro x
      simpa using congrFun (h.one x 0) 1
    · intro x
      rw [h.imag]
  have g₀ (z : ℂ) : F true z 0 1 = 0 := by
    refine vanishes (f := fun z => F true z 0 1)
      (differentiable_pi.mp (h.base true 0) 1) (m := u⁻¹) (by simp [hu]) (by simpa using hn) ?_ ?_ z
    · intro x
      simpa using congrFun (h.reciprocal x 0) 1
    · intro x
      rw [h.imag]
  have h₀ (a : ℂ) : F false z a 0 = F true z 0 0 := by
    refine projective_constant (f := fun w => F false z w 0) (g := fun w => F true z w 0)
      (differentiable_pi.mp (h.fiber false z) 0)
      (differentiable_pi.mp (h.fiber true z) 0).continuous.continuousAt ?_ a
    intro y hy
    exact (congrFun (h.change z y hy) 0).symm
  refine ⟨(h₀ w).trans (h₀ 0).symm,?_⟩
  exact projective_linear (f := fun w => F false z w 1) (g := fun w => F true z w 1)
    (differentiable_pi.mp (h.fiber false z) 1) (differentiable_pi.mp (h.fiber true z) 1)
    (f₀ z) (g₀ z) (fun y hy => congrFun (h.change z y hy) 1) w

theorem classification (hu : ‖u‖ = 1) (hn : u ≠ 1) :
    ∃ c d : ℂ, (∀ z w, F false z w = ![c,d*w]) ∧ (∀ z w, F true z w = ![c,-d*w]) := by
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (by simp [hu])
  have hc (z : ℂ) : F false z 0 0 = F false 0 0 0 := by
    refine constant (f := fun z => F false z 0 0)
      (differentiable_pi.mp (h.base false 0) 0)
      (norm_one (α := ℂ)) (norm_one (α := ℂ)) ?_ ?_ z 0
    · intro x
      simpa using congrFun (h.one x 0) 0
    · intro x
      rw [h.imag,one_mul]
  have hd (z : ℂ) : F false z 1 1 = F false 0 1 1 := by
    refine constant (f := fun z => F false z 1 1)
      (differentiable_pi.mp (h.base false 1) 1)
      (norm_one (α := ℂ)) (norm_one (α := ℂ)) ?_ ?_ z 0
    · intro x
      have e : F false (x+1) (u*1) 1 = u * F false x 1 1 := congrFun (h.one x 1) 1
      rw [(h.fiber_formula hu hn _ _).2,mul_one,mul_comm] at e
      exact (mul_left_cancel₀ hu' e).trans (one_mul _).symm
    · intro x
      rw [h.imag,one_mul]
  have hf (z w : ℂ) : F false z w = ![F false 0 0 0,F false 0 1 1*w] := by
    obtain ⟨h₀,h₁⟩ := h.fiber_formula hu hn z w
    rw [hc] at h₀
    rw [hd] at h₁
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
  refine ⟨_,_,hf,fun z w => ?_⟩
  have he : (fun a => F true z a) =ᶠ[𝓝[≠] w]
      fun a => ![F false 0 0 0,-F false 0 1 1*a] := by
    have hnz : ∀ᶠ a in 𝓝[≠] w, a ≠ (0:ℂ) := by
      by_cases hw : w = 0
      · subst w
        exact self_mem_nhdsWithin
      · exact (eventually_ne_nhds hw).filter_mono nhdsWithin_le_nhds
    filter_upwards [hnz] with a ha
    have hh := h.change z a⁻¹ (inv_ne_zero ha)
    rw [inv_inv,hf] at hh
    rw [hh]
    simp
    field_simp
  have hg : Continuous (fun a => ![F false 0 0 0,-F false 0 1 1*a]) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact tendsto_nhds_unique
    (((h.fiber true z).continuous.continuousAt.continuousWithinAt).congr' he)
    hg.continuousAt.continuousWithinAt

end FieldLaw
end NonlinearBKNMorphism.Polarized.Jumping.Lattice

