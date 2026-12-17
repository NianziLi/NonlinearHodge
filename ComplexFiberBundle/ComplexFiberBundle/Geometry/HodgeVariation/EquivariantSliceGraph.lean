import ComplexFiberBundle.Geometry.HodgeVariation.EquivariantNormal
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {Γ : Type*} [Group Γ] [Fintype Γ]

open TwoLevelSlice

variable {H P M : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
    {T : H →L[ℂ] P} {K : P →L[ℂ] M}

/-- An equivariant family of tangent directions integrates to a locally
equivariant graph of solutions. The normal right inverse is also equivariant. -/
theorem integrate_equivariant_subspace
    (ρ : Γ →* (H ≃L[ℂ] H)) (τ : Γ →* (P ≃L[ℂ] P)) (υ : Γ →* (M ≃L[ℂ] M))
    (hs : Function.Surjective K) (hT : ∀ h, K (T h) = 0)
    (eT : ∀ γ h, T (ρ γ h) = τ γ (T h))
    {f : P → M} (hf : f 0 = 0) (sf : ContDiffAt ℂ 1 f 0) (df : HasFDerivAt f K 0)
    (ef : ∀ γ, ∀ᶠ x in 𝓝 0, f (τ γ x) = υ γ (f x)) :
    ∃ s : H → P, s 0 = 0 ∧ ContDiffAt ℂ 1 s 0 ∧ HasFDerivAt s T 0 ∧
      (∀ᶠ h in 𝓝 0, f (s h) = 0) ∧ (∀ γ, ∀ᶠ y in 𝓝 0, s (ρ γ y) = τ γ (s y)) ∧
      ∃ R : M →L[ℂ] P, (∀ w, K (R w) = w) ∧ (∀ γ w, R (υ γ w) = τ γ (R w)) ∧
        ∀ᶠ p : H × M in 𝓝 0, f (T p.1 + R p.2) = 0 → T p.1 + R p.2 = s p.1 := by
  let _ := FiniteDimensional.completeSpace ℂ H
  obtain ⟨R,hR,eR⟩ := equivariant_normal_inverse τ υ hs df ef
  let b := T.coprod R
  have eb (g : Γ) (y : H) (w : M) : b (ρ g y,υ g w) = τ g (b (y,w)) := by
    change T (ρ g y) + R (υ g w) = τ g (T y + R w)
    rw [eT,eR,map_add]
  have eqn : Equation (f ∘ b) := by
    have df' : HasFDerivAt f K (b 0) := by simpa only [map_zero] using df
    have sf' : ContDiffAt ℂ 1 f (b 0) := by simpa only [map_zero] using sf
    have hp : K.comp b = ContinuousLinearMap.snd ℂ H M := by
      apply ContinuousLinearMap.ext
      intro v
      change K (T v.1 + R v.2) = v.2
      rw [map_add,hT,hR,zero_add]
    refine ⟨by simp [hf],sf'.comp 0 b.contDiff.contDiffAt,?_⟩
    rw [← hp]
    exact df'.comp 0 b.hasFDerivAt
  obtain ⟨φ,hφ,sφ,dφ,hsol,hu⟩ := graph eqn
  let r := fun h => (h,φ h)
  have hr : r 0 = 0 := Prod.ext rfl hφ
  have sr : ContDiffAt ℂ 1 r 0 := contDiffAt_id.prodMk sφ
  have dr : HasFDerivAt r (ContinuousLinearMap.inl ℂ H M) 0 :=
    (hasFDerivAt_id (0 : H)).prodMk dφ
  have ht : Tendsto (b ∘ r) (𝓝 0) (𝓝 0) := by
    have hh : ContinuousAt (b ∘ r) 0 := b.continuous.continuousAt.comp sr.continuousAt
    simpa only [ContinuousAt,Function.comp_apply,hr,map_zero] using hh
  refine ⟨b ∘ r,by simp only [Function.comp_apply,hr,map_zero],
    b.contDiff.contDiffAt.comp 0 sr,?_,hsol,?_,R,hR,eR,?_⟩
  · have hd : b.comp (ContinuousLinearMap.inl ℂ H M) = T := by
      apply ContinuousLinearMap.ext
      intro h
      change T h + R 0 = T h
      rw [map_zero,add_zero]
    rw [← hd]
    exact b.hasFDerivAt.comp 0 dr
  · intro g
    have hp : Tendsto (fun y => (ρ g y,υ g (φ y))) (𝓝 0) (𝓝 0) := by
      have ht₁ : Tendsto (ρ g) (𝓝 0) (𝓝 0) := by
        simpa only [map_zero] using (ρ g).continuous.continuousAt (x := 0) |>.tendsto
      have ht₂ : Tendsto (fun y => υ g (φ y)) (𝓝 0) (𝓝 0) := by
        have hh : ContinuousAt (fun y => υ g (φ y)) 0 :=
          ((υ g).continuous.continuousAt.comp sφ.continuousAt)
        simpa only [ContinuousAt,hφ,map_zero] using hh
      exact ht₁.prodMk_nhds ht₂
    filter_upwards [hsol,ht.eventually (ef g),hp.eventually hu] with y hy hey hyp
    have hs' : f (b (ρ g y,υ g (φ y))) = 0 := by
      rw [eb,show f (τ g (b (y,φ y))) = υ g (f (b (y,φ y))) from hey,
        show f (b (y,φ y)) = 0 from hy,map_zero]
    have eφ : υ g (φ y) = φ (ρ g y) := hyp hs'
    change b (ρ g y,φ (ρ g y)) = τ g (b (y,φ y))
    rw [← eφ,eb]
  · filter_upwards [hu] with p hp
    intro h
    exact congrArg b (show p = r p.1 from Prod.ext rfl (hp h))

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
