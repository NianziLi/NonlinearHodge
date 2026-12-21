import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Affine reparametrization of a constant-speed segment in a chart -/

noncomputable section
open Set
open scoped ContDiff
namespace NonlinearBKNMorphism.Schwarz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem speed_of_reparametrization (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (U : Set E) {a b D : ℝ} {c : ℝ → E}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ c t ∧ c t ∈ U ∧
      g (c t) (deriv c t) (deriv c t) = ((b-a)*D)^2)
    (s : ℝ → ℝ) {r : ℝ} (hs : ContDiff ℝ ∞ s) (hd : ∀ t, HasDerivAt s r t)
    (hr : (r * (b-a))^2 = 1) (hm : MapsTo s (Icc a b) (Icc 0 1)) :
    ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ (c ∘ s) t ∧ (c ∘ s) t ∈ U ∧
      g ((c ∘ s) t) (deriv (c ∘ s) t) (deriv (c ∘ s) t) = D^2 := by
  intro t ht
  obtain ⟨h₁,h₂,h₃⟩ := hc _ (hm ht)
  refine ⟨h₁.comp t hs.contDiffAt, h₂, ?_⟩
  have he : deriv (c ∘ s) t = r • deriv c (s t) :=
    (((h₁.differentiableAt (by simp)).hasDerivAt).scomp t (hd t)).deriv
  rw [he, Function.comp_apply, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, h₃]
  rw [← mul_assoc, ← pow_two, ← mul_pow, ← mul_assoc, mul_pow (r * (b-a)), hr, one_mul]

/-- Reparametrize a segment on `[0,1]` to an arbitrary nondegenerate time
interval, preserving its image constraint and giving both orientations. -/
theorem reparametrize_minimizer {x y : E} (g : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E)
    {a b D : ℝ} (hab : a < b) {c : ℝ → E} (hc0 : c 0 = x) (hc1 : c 1 = y)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ c t ∧ c t ∈ U ∧
      g (c t) (deriv c t) (deriv c t) = ((b-a)*D)^2) :
    (∃ u : ℝ → E, u a = x ∧ u b = y ∧ ∀ t ∈ Icc a b,
      ContDiffAt ℝ ∞ u t ∧ u t ∈ U ∧ g (u t) (deriv u t) (deriv u t) = D^2) ∧
    (∃ u : ℝ → E, u a = y ∧ u b = x ∧ ∀ t ∈ Icc a b,
      ContDiffAt ℝ ∞ u t ∧ u t ∈ U ∧ g (u t) (deriv u t) (deriv u t) = D^2) := by
  have h : 0 < b - a := sub_pos.mpr hab
  constructor
  · let s := fun t => (t - a) / (b - a)
    refine ⟨c ∘ s, by simp [s,hc0], by simp [s,div_self h.ne',hc1], ?_⟩
    apply speed_of_reparametrization g U hc s (r := 1 / (b-a))
    · unfold s
      fun_prop
    · intro t
      exact ((hasDerivAt_id' t).sub_const a).div_const _
    · rw [div_mul_cancel₀ _ h.ne', one_pow]
    · intro t ht
      exact ⟨div_nonneg (sub_nonneg.mpr ht.1) h.le,
        (div_le_one h).mpr (sub_le_sub ht.2 le_rfl)⟩
  · let s := fun t => (b - t) / (b - a)
    refine ⟨c ∘ s, by simp [s,div_self h.ne',hc1], by simp [s,hc0], ?_⟩
    apply speed_of_reparametrization g U hc s (r := -1 / (b-a))
    · unfold s
      fun_prop
    · intro t
      exact ((hasDerivAt_id' t).const_sub b).div_const _
    · rw [div_mul_cancel₀ _ h.ne']
      simp
    · intro t ht
      exact ⟨div_nonneg (sub_nonneg.mpr ht.2) h.le,
        (div_le_one h).mpr (sub_le_sub le_rfl ht.1)⟩

end NonlinearBKNMorphism.Schwarz
