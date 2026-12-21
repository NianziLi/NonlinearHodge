import NonlinearBKNMorphism.Examples.Subfibrations.HiggsWeighted

/-!
# The uniform bound for mean-zero Poisson solutions

Compactness and rigidity for an almost harmonic family give a uniform
inverse estimate. The normalization is any continuous linear functional
sending the constant function 1 to 1.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

open Filter InnerProductSpace Laplacian
open scoped Topology ContinuousMap

variable {S ι : Type*} [TopologicalSpace S] [CompactSpace S] {E : Bundle S ι}
    {Q : ι → ℂ → ℝ}

/-- The compactness statement needed for the inverse estimate. -/
def CompactLimit (E : Bundle S ι) (Q : ι → ℂ → ℝ) : Prop :=
  ∀ u f : ℕ → C(S,ℝ), (∀ n, ‖u n‖ ≤ 1) → (∀ n, E.WeightedEquation Q (u n) (f n)) →
    Tendsto f atTop (𝓝 0) →
    ∃ (v : C(S,ℝ)) (s : ℕ → ℕ), StrictMono s ∧ Tendsto (u ∘ s) atTop (𝓝 v) ∧ ∀ x y, v x = v y

theorem CompactLimit.estimate [Nonempty S] (hc : E.CompactLimit Q)
    (L : C(S,ℝ) →ₗ[ℝ] ℝ) (hL : Continuous L) (h1 : L 1 = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u f, L u = 0 → E.WeightedEquation Q u f → ‖u‖ ≤ C * ‖f‖ := by
  by_contra! h
  have bad (n : ℕ) : ∃ u f : C(S,ℝ), L u = 0 ∧ E.WeightedEquation Q u f ∧
      ‖u‖ = 1 ∧ ‖f‖ ≤ 1 / ((n : ℝ) + 1) := by
    obtain ⟨u,f,hu,he,hb⟩ := h ((n : ℝ) + 1) (by positivity)
    have hn : 0 < ‖u‖ := lt_of_le_of_lt (by positivity) hb
    refine ⟨‖u‖⁻¹ • u, ‖u‖⁻¹ • f, by rw [map_smul,hu,smul_zero], he.smul _, ?_, ?_⟩
    · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
    · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hn,
        ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
      exact hb.le
  choose u f hu he hb hf using bad
  have ht : Tendsto f atTop (𝓝 0) :=
    squeeze_zero_norm hf tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨v,s,_,hv,heq⟩ := hc u f (fun n => (hb n).le) he ht
  have hn : ‖v‖ = 1 := tendsto_nhds_unique hv.norm
    (show Tendsto (fun n => ‖(u ∘ s) n‖) atTop (𝓝 1) by
      simp only [Function.comp_apply,hb]; exact tendsto_const_nhds)
  have hz : L v = 0 := tendsto_nhds_unique ((hL.tendsto v).comp hv)
    (show Tendsto (L ∘ u ∘ s) atTop (𝓝 0) by
      simp only [Function.comp_def,hu]; exact tendsto_const_nhds)
  obtain ⟨x⟩ := ‹Nonempty S›
  have hv' : v = v x • (1 : C(S,ℝ)) := by
    ext y
    simpa only [ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
      using heq y x
  rw [hv',map_smul,h1,smul_eq_mul,mul_one] at hz
  rw [hv',hz,zero_smul,norm_zero] at hn
  exact zero_ne_one hn

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle
