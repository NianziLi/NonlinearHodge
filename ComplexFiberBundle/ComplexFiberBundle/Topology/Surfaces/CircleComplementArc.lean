import Mathlib

open Set Function
open scoped unitInterval Real

noncomputable section
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts

private def HasOtherArc (a : I → ℂ) : Prop :=
  ∃ b : I → ℂ, Continuous b ∧ Injective b ∧ (∀ t, b t ∈ Metric.sphere (0:ℂ) 1) ∧
    b 0 = a 0 ∧ b 1 = a 1 ∧ Metric.sphere (0:ℂ) 1 = range a ∪ range b ∧
    ∀ u v, a u = b v → u = v ∧ (u = 0 ∨ u = 1)

private theorem reverse_arc {a : I → ℂ} (h : HasOtherArc (a ∘ σ)) :
    HasOtherArc a := by
  obtain ⟨b,hb,hi,hc,h₀,h₁,hcov,hmeet⟩ := h
  refine ⟨b ∘ σ, hb.comp unitInterval.continuous_symm,
    hi.comp unitInterval.symm_bijective.injective, fun t => hc (σ t), ?_, ?_, ?_, ?_⟩
  · simpa using h₁
  · simpa using h₀
  · simpa only [unitInterval.symm_bijective.surjective.range_comp] using hcov
  · intro u v he
    obtain ⟨h₁,h₂⟩ := hmeet (σ u) (σ v) (by simpa using he)
    exact ⟨unitInterval.symm_inj.mp h₁,
      h₂.symm.imp unitInterval.symm_eq_one.mp unitInterval.symm_eq_zero.mp⟩

/-- For a positively oriented lift, traverse the remaining portion of
one turn backwards so the two parametrizations have matching endpoints. -/
private theorem ascending_arc {a : I → ℂ} (hi : Injective a)
    (hc : ∀ t, a t ∈ Metric.sphere (0:ℂ) 1)
    (θ : I → ℝ) (ht : Continuous θ) (hm : StrictMono θ)
    (he : ∀ t, (Circle.exp (θ t) : ℂ) = a t) : HasOtherArc a := by
  have h01 : (0:I) < 1 := unitInterval.pos_iff_ne_zero.mpr one_ne_zero
  have hl : θ 0 < θ 1 := hm h01
  let p := θ 0 + 2 * π
  have hτ : 0 < 2 * π := by positivity
  have hp : θ 1 < p := by
    by_contra! h
    obtain ⟨t,_,e⟩ := intermediate_value_Icc h01.le ht.continuousOn
      (show p ∈ Icc (θ 0) (θ 1) from ⟨by unfold p; linarith, h⟩)
    have h₀ : t = 0 := by
      apply hi
      rw [← he t, ← he 0, e]
      exact congrArg Subtype.val (Circle.exp_add_two_pi (θ 0))
    rw [h₀] at e
    unfold p at e
    linarith
  let β := fun t : I => p - (t : ℝ) * (p - θ 1)
  have hβ : Continuous β := by unfold β; fun_prop
  have h₀ : β 0 = p := by simp [β]
  have h₁ : β 1 = θ 1 := by simp [β]
  have hanti : StrictAnti β := by
    intro u v huv
    exact sub_lt_sub_left (mul_lt_mul_of_pos_right (show (u:ℝ) < v from huv) (sub_pos.mpr hp)) p
  have hbnd (t : I) : β t ∈ Icc (θ 1) p :=
    ⟨h₁ ▸ hanti.antitone (unitInterval.le_one' (t := t)),
      h₀ ▸ hanti.antitone (unitInterval.nonneg' (t := t))⟩
  let b := fun t => (Circle.exp (β t) : ℂ)
  have hb : Continuous b := continuous_subtype_val.comp (Circle.exp.continuous.comp hβ)
  have hib : Injective b := by
    intro u v e
    have h : p - θ 1 < 2 * π := by unfold p; linarith
    exact hanti.injective (Circle.exp_injOn_Icc h (hbnd u) (hbnd v) (Circle.ext e))
  have hbc (t : I) : b t ∈ Metric.sphere (0:ℂ) 1 := (Circle.exp (β t)).property
  have hb₀ : b 0 = a 0 := by
    unfold b
    rw [h₀, show p = θ 0 + 2 * π from rfl, Circle.exp_add_two_pi, he]
  have hb₁ : b 1 = a 1 := by unfold b; rw [h₁, he]
  refine ⟨b,hb,hib,hbc,hb₀,hb₁,?_,?_⟩
  · apply Set.Subset.antisymm _ (union_subset (range_subset_iff.mpr hc) (range_subset_iff.mpr hbc))
    intro z hz
    obtain ⟨s,hs,e⟩ := (Circle.periodic_exp.image_Icc hτ (θ 0)).symm ▸
      (show (⟨z,hz⟩ : Circle) ∈ range Circle.exp from Circle.exp_surjective _)
    have es : (Circle.exp s : ℂ) = z := congrArg Subtype.val e
    rcases le_total s (θ 1) with h|h
    · obtain ⟨t,_,ht'⟩ := intermediate_value_Icc h01.le ht.continuousOn
        (show s ∈ Icc (θ 0) (θ 1) from ⟨hs.1,h⟩)
      exact Or.inl ⟨t, by rw [← he t, ht', es]⟩
    · obtain ⟨t,_,ht'⟩ := intermediate_value_Icc' h01.le hβ.continuousOn
        (show s ∈ Icc (β 1) (β 0) by rw [h₀,h₁]; exact ⟨h,hs.2⟩)
      exact Or.inr ⟨t, by unfold b; rw [ht', es]⟩
  · intro u v huv
    by_cases h : v = 0
    · subst v
      have e := hi (huv.trans hb₀)
      exact ⟨e, Or.inl e⟩
    have hu : θ u ∈ Ico (θ 0) p := ⟨hm.monotone unitInterval.nonneg',
      (hm.monotone unitInterval.le_one').trans_lt hp⟩
    have hv : β v ∈ Ico (θ 0) p := ⟨hl.le.trans (hbnd v).1, by
      rw [← h₀]
      exact hanti (unitInterval.pos_iff_ne_zero.mpr h)⟩
    have e : θ u = β v := Circle.exp_injOn_Ico
      (show p - θ 0 ≤ 2 * π by unfold p; linarith) hu hv
      (Circle.ext ((he u).trans huv))
    have eu : u = 1 := hm.injective (le_antisymm (hm.monotone unitInterval.le_one')
      (e ▸ (hbnd v).1))
    have ev : v = 1 := hib (huv.symm.trans (by rw [eu, hb₁]))
    exact ⟨eu.trans ev.symm, Or.inr eu⟩

/-- Complete any embedded closed arc of the unit circle by a second
embedded arc. The endpoints occur in the same order on both paths. -/
theorem circle_complement_arc (a : I → ℂ) (ha : Continuous a) (hi : Injective a)
    (hc : ∀ t, a t ∈ Metric.sphere (0:ℂ) 1) :
    ∃ b : I → ℂ, Continuous b ∧ Injective b ∧ (∀ t, b t ∈ Metric.sphere (0:ℂ) 1) ∧
      b 0 = a 0 ∧ b 1 = a 1 ∧ Metric.sphere (0:ℂ) 1 = range a ∪ range b ∧
      ∀ u v, a u = b v → u = v ∧ u.val ∈ ({0,1} : Set ℝ) := by
  let A : ContinuousMap I Circle := ⟨fun t => ⟨a t,hc t⟩, ha.subtype_mk _⟩
  obtain ⟨x,hx⟩ := Circle.exp_surjective (A 0)
  obtain ⟨θ,hθ,_⟩ := Circle.isCoveringMap_exp.exists_path_lifts A x hx.symm
  have he (t) : (Circle.exp (θ t) : ℂ) = a t := congrArg Subtype.val (congrFun hθ t)
  have hθi : Injective θ := by
    intro s t hst
    exact hi (by rw [← he s, ← he t, hst])
  have hr : HasOtherArc a := by
    rcases θ.continuous.strictMono_of_inj hθi with h|h
    · exact ascending_arc hi hc θ θ.continuous h he
    · exact reverse_arc (ascending_arc (hi.comp unitInterval.symm_bijective.injective)
        (fun t => hc (σ t)) (θ ∘ σ) (θ.continuous.comp unitInterval.continuous_symm)
        (h.comp unitInterval.strictAnti_symm) (fun t => he (σ t)))
  obtain ⟨b,hb,hbi,hbc,h₀,h₁,hcov,hmeet⟩ := hr
  refine ⟨b,hb,hbi,hbc,h₀,h₁,hcov,?_⟩
  intro u v huv
  obtain ⟨e,h⟩ := hmeet u v huv
  exact ⟨e,by rcases h with rfl|rfl <;> simp⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
