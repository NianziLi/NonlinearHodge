import ComplexFiberBundle.Geometry.HodgeVariation.EquivariantNormal
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {Γ : Type*} [Group Γ] [Fintype Γ]

section Algebraic
variable {H V W : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Average a system of representatives while preserving any linear data
that already transform correctly on the system. No topology is needed. -/
theorem average_representative_of_constraint (ρ : Γ →* (H ≃ₗ[ℂ] H))
    (τ : Γ →* (V ≃ₗ[ℂ] V)) (β : H →ₗ[ℂ] V) (D : V →ₗ[ℂ] W)
    (h : ∀ g y, D (τ g (β y)) = D (β (ρ g y))) :
    ∃ β' : H →ₗ[ℂ] V, (∀ y, D (β' y) = D (β y)) ∧
        ∀ g y, β' (ρ g y) = τ g (β' y) := by
  let β' : H →ₗ[ℂ] V := (Fintype.card Γ : ℂ)⁻¹ • ∑ g : Γ,
    (τ g).toLinearMap.comp (β.comp (ρ g).symm.toLinearMap)
  have he (y) : β' y = (Fintype.card Γ : ℂ)⁻¹ • ∑ g : Γ, τ g (β ((ρ g).symm y)) := by
    simp [β',LinearMap.sum_apply]
  refine ⟨β',?_,?_⟩
  · intro y
    have hc : (Fintype.card Γ : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := Γ)).ne'
    rw [he,map_smul,map_sum]
    simp only [h,LinearEquiv.apply_symm_apply,Finset.sum_const,Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ hc]
  · intro g y
    rw [he,he,map_smul,map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_ |>.symm
    intro k
    rw [show (Equiv.mulLeft g) k = g * k from rfl,map_mul,map_mul]
    change τ g (τ k (β ((ρ k).symm y))) =
      τ g (τ k (β ((ρ k).symm ((ρ g).symm (ρ g y)))))
    rw [LinearEquiv.symm_apply_apply]

theorem average_representative (ρ : Γ →* (H ≃ₗ[ℂ] H)) (τ : Γ →* (V ≃ₗ[ℂ] V))
    (υ : Γ →* (W ≃ₗ[ℂ] W)) (β : H →ₗ[ℂ] V) (D : V →ₗ[ℂ] W)
    (hD : ∀ g v, D (τ g v) = υ g (D v)) (hβ : ∀ g y, D (β (ρ g y)) = υ g (D (β y))) :
    ∃ β' : H →ₗ[ℂ] V, (∀ y, D (β' y) = D (β y)) ∧ ∀ g y, β' (ρ g y) = τ g (β' y) :=
  average_representative_of_constraint ρ τ β D fun g y => (hD g (β y)).trans (hβ g y).symm

end Algebraic

variable {H V W B : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup B] [Module ℂ B]

/-- Transfer a group action on representatives to the finite parameter
space using a basis of classes. The original representatives need not be
equivariant. Both their classes and their normalized base parts are retained. -/
theorem normalized_average (τ : Γ →* (V ≃ₗ[ℂ] V))
    (q : V →ₗ[ℂ] W) (p : V →ₗ[ℂ] B) (r : W →ₗ[ℂ] B) (β : H →ₗ[ℂ] V)
    (hb : Function.Bijective (q.comp β)) (hn : ∀ y, p (β y) = r (q (β y)))
    (hq : ∀ g v w, q v = q w → q (τ g v) = q (τ g w))
    (hp : ∀ g v, p (τ g v) = p v) (hr : ∀ g v, r (q (τ g v)) = r (q v)) :
    ∃ (ρ : Γ →* (H ≃L[ℂ] H)) (β' : H →ₗ[ℂ] V),
      (∀ y, q (β' y) = q (β y)) ∧ (∀ y, p (β' y) = p (β y)) ∧
      (∀ g y, β' (ρ g y) = τ g (β' y)) ∧ (∀ g v y, q v = q (β y) →
        q (τ g v) = q (β (ρ g y))) := by
  let e := LinearEquiv.ofBijective (q.comp β) hb
  let σ := fun g => e.symm.toLinearMap.comp (q.comp ((τ g).toLinearMap.comp β))
  have hs (g y) : q (β (σ g y)) = q (τ g (β y)) := e.apply_symm_apply _
  have h1 (y) : σ 1 y = y := by
    apply hb.injective
    change q (β (σ 1 y)) = q (β y)
    rw [hs,map_one]
    rfl
  have hm (g k y) : σ (g * k) y = σ g (σ k y) := by
    apply hb.injective
    change q (β (σ (g * k) y)) = q (β (σ g (σ k y)))
    rw [hs,hs,map_mul]
    exact hq g _ _ (hs k y).symm
  let π : Γ →* (H ≃ₗ[ℂ] H) :=
    { toFun := fun g => LinearEquiv.ofLinearMap (σ g) (σ g⁻¹)
        (LinearMap.ext fun y => by change σ g (σ g⁻¹ y) = y; rw [← hm,mul_inv_cancel,h1])
        (LinearMap.ext fun y => by change σ g⁻¹ (σ g y) = y; rw [← hm,inv_mul_cancel,h1])
      map_one' := LinearEquiv.ext h1
      map_mul' := fun g k => LinearEquiv.ext (hm g k) }
  let ρ : Γ →* (H ≃L[ℂ] H) :=
    { toFun := fun g => (π g).toContinuousLinearEquiv
      map_one' := ContinuousLinearEquiv.ext (funext h1)
      map_mul' := fun g k => ContinuousLinearEquiv.ext (funext (hm g k)) }
  have hc (g y) : (q.prod p) (τ g (β y)) = (q.prod p) (β (π g y)) := by
    refine Prod.ext (hs g y).symm ?_
    change p (τ g (β y)) = p (β (σ g y))
    rw [hp,hn,hn,hs,hr]
  obtain ⟨β',hβ',he⟩ := average_representative_of_constraint π τ β (q.prod p) hc
  refine ⟨ρ,β',fun y => congrArg Prod.fst (hβ' y),fun y => congrArg Prod.snd (hβ' y),he,?_⟩
  intro g v y hy
  exact (hq g _ _ hy).trans (hs g y).symm

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
