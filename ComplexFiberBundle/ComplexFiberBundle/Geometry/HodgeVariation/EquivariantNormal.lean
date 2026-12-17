import ComplexFiberBundle.Geometry.HodgeVariation.SplitSurjection
import ComplexFiberBundle.Geometry.HodgeVariation.SplitEquationGraph
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {Γ : Type*} [Group Γ] [Fintype Γ]

section Averaging
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The Reynolds operator on bounded complex linear maps. -/
def averagedMap (ρ : Γ →* (E ≃L[ℂ] E)) (τ : Γ →* (F ≃L[ℂ] F)) (L : E →L[ℂ] F) :
    E →L[ℂ] F :=
  (Fintype.card Γ : ℂ)⁻¹ • ∑ g : Γ,
    (τ g).toContinuousLinearMap.comp (L.comp (ρ g).symm.toContinuousLinearMap)

theorem averagedMap_apply (ρ : Γ →* (E ≃L[ℂ] E)) (τ : Γ →* (F ≃L[ℂ] F))
    (L : E →L[ℂ] F) (x : E) :
    averagedMap ρ τ L x = (Fintype.card Γ : ℂ)⁻¹ • ∑ g : Γ, τ g (L ((ρ g).symm x)) := by
  simp [averagedMap, sum_apply]

theorem averagedMap_equivariant (ρ : Γ →* (E ≃L[ℂ] E)) (τ : Γ →* (F ≃L[ℂ] F))
    (L : E →L[ℂ] F) (g : Γ) (x : E) :
    averagedMap ρ τ L (ρ g x) = τ g (averagedMap ρ τ L x) := by
  rw [averagedMap_apply,averagedMap_apply,map_smul,map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_ |>.symm
  intro k
  rw [show (Equiv.mulLeft g) k = g * k from rfl,map_mul,map_mul]
  change τ g (τ k (L ((ρ k).symm x))) =
    τ g (τ k (L ((ρ k).symm ((ρ g).symm (ρ g x)))))
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- A linear constraint that holds on every conjugate holds on their average. -/
theorem averagedMap_constraint {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    (ρ : Γ →* (E ≃L[ℂ] E)) (τ : Γ →* (F ≃L[ℂ] F))
    (L : E →L[ℂ] F) (D : F →L[ℂ] N) (x : E) (z : N)
    (h : ∀ g, D (τ g (L ((ρ g).symm x))) = z) :
    D (averagedMap ρ τ L x) = z := by
  have hc : (Fintype.card Γ : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := Γ)).ne'
  rw [averagedMap_apply,map_smul,map_sum]
  simp only [h,Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ hc]

end Averaging

variable {P M : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M] {K : P →L[ℂ] M}

omit [Fintype Γ] [CompleteSpace P] [CompleteSpace M] in
theorem equivariant_derivative
    (τ : Γ →* (P ≃L[ℂ] P)) (υ : Γ →* (M ≃L[ℂ] M))
    {f : P → M} (df : HasFDerivAt f K 0)
    (ef : ∀ γ, ∀ᶠ x in 𝓝 0, f (τ γ x) = υ γ (f x))
    (g : Γ) (x : P) : K (τ g x) = υ g (K x) := by
  have hd : HasFDerivAt f K (τ g 0) := by rw [map_zero]; exact df
  have h₁ := hd.comp 0 (τ g).toContinuousLinearMap.hasFDerivAt
  have h₂ := (υ g).toContinuousLinearMap.hasFDerivAt.comp 0 df
  have he : (f ∘ (τ g)) =ᶠ[𝓝 0] ((υ g) ∘ f) := ef g
  exact DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq he)) x

/-- Differentiating the local equivariance at the fixed point then averaging
a Hilbert right inverse gives an invariant choice of normal directions. -/
theorem equivariant_normal_inverse
    (τ : Γ →* (P ≃L[ℂ] P)) (υ : Γ →* (M ≃L[ℂ] M)) (hs : Function.Surjective K)
    {f : P → M} (df : HasFDerivAt f K 0)
    (ef : ∀ γ, ∀ᶠ x in 𝓝 0, f (τ γ x) = υ γ (f x)) :
    ∃ R : M →L[ℂ] P, (∀ w, K (R w) = w) ∧ (∀ γ w, R (υ γ w) = τ γ (R w)) := by
  have hk := equivariant_derivative τ υ df ef
  obtain ⟨L,hL⟩ := hilbertRightInverse K hs
  refine ⟨averagedMap υ τ L,?_,averagedMap_equivariant υ τ L⟩
  intro w
  apply averagedMap_constraint
  intro g
  rw [hk,hL,ContinuousLinearEquiv.apply_symm_apply]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
