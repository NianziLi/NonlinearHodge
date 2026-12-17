import Mathlib

noncomputable section
open Filter Topology Set Metric
open scoped BigOperators
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

variable {X : Type*} [MetricSpace X] {A : Type*}
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  (L : A → W) (K : A → Set X)


/-- Local generation of a class by arbitrarily small pieces of the same support. -/
def CanLocalize : Prop :=
  ∀ (a : A) (r : ℝ), 0 < r →
   L a ∈ Submodule.span ℂ {w | ∃ b, L b = w ∧ K b ⊆ K a ∧ ∃ x, K b ⊆ ball x r}

variable {L K} {ι : Type*} [Fintype ι] {v : ι → A}

private theorem replace_one [DecidableEq ι] (hi : LinearIndependent ℂ (L ∘ v))
    (i : ι) (a : A) (ha : L a ∉ Submodule.span ℂ ((L ∘ v) '' {i}ᶜ)) :
    LinearIndependent ℂ (L ∘ Function.update v i a) := by
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro c hc
  let S := Submodule.span ℂ ((L ∘ v) '' {i}ᶜ)
  have h : c i • L a ∈ S := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.comp_apply,
      Function.update_self, add_eq_zero_iff_eq_neg] at hc
    rw [hc]
    apply S.neg_mem
    apply Submodule.sum_mem
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    rw [Function.comp_apply,Function.update_of_ne hji]
    exact S.smul_mem _ (Submodule.subset_span ⟨j,hji,rfl⟩)
  have hc0 : c i = 0 := by
    by_contra he
    exact ha ((S.smul_mem_iff he).mp h)
  apply hi c
  refine Eq.trans (Finset.sum_congr rfl ?_) hc
  intro j _
  by_cases hj : j = i
  · simp [hj,hc0]
  · simp [Function.update_of_ne hj]

/-- Shrink any independent family without enlarging any support. -/
theorem shrink_supports (hl : CanLocalize L K) (hi : LinearIndependent ℂ (L ∘ v))
    {r : ℝ} (hr : 0 < r) :
    ∃ u : ι → A, LinearIndependent ℂ (L ∘ u) ∧ (∀ i, K (u i) ⊆ K (v i)) ∧
      ∀ i, ∃ x, K (u i) ⊆ ball x r := by
  classical
  suffices ∀ s : Finset ι, ∃ u : ι → A, LinearIndependent ℂ (L ∘ u) ∧
      (∀ i, K (u i) ⊆ K (v i)) ∧ ∀ i ∈ s, ∃ x, K (u i) ⊆ ball x r by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨v,hi,fun _ => Subset.rfl,by simp⟩
  | @insert i s hni ih =>
    obtain ⟨u,hu,huk,hur⟩ := ih
    let S := Submodule.span ℂ ((L ∘ u) '' {i}ᶜ)
    obtain ⟨a,ha,hs,hr'⟩ : ∃ a, L a ∉ S ∧ K a ⊆ K (u i) ∧ ∃ x, K a ⊆ ball x r := by
      by_contra h
      apply hu.notMem_span i
      refine Submodule.span_le.mpr ?_ (hl (u i) r hr)
      rintro _ ⟨b,rfl,hb,x,hx⟩
      by_contra hn
      exact h ⟨b,hn,hb,x,hx⟩
    refine ⟨Function.update u i a,replace_one hu i a ha,?_,?_⟩
    · intro j
      by_cases hj : j = i
      · simpa [hj] using hs.trans (huk i)
      · simpa [Function.update_of_ne hj] using huk j
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simpa using hr'
      · have hji : j ≠ i := fun e => hni (e ▸ hj)
        simpa [Function.update_of_ne hji] using hur j hj

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
