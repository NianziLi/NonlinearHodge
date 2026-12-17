import ComplexFiberBundle.Geometry.HodgeVariation.InverseFrameVelocity

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {g : ℂ → L ≃ₗ[ℂ] L} {z : ℂ} {g₁ g₂ : L}

variable {E₀ : ℂ → L ≃ₗ[ℂ] L} {A B A' B' : L} {l₀ μ : ℂ}

/-- Precomposition by the inverse gauge subtracts its right logarithmic
derivative from the transported right-hand connection coefficient. -/
theorem precompose_frame_velocity
    (hE : ∀ x, DzAt (fun w => E₀ w x) z (E₀ z ⁅A',x⁆ - ⁅A,E₀ z x⁆) ∧
      DbarAt (fun w => E₀ w x) z (E₀ z ⁅B',x⁆ - ⁅B,E₀ z x⁆))
    (hg : ∀ x, DzAt (fun w => g w x) z ⁅g₁,g z x⁆ ∧
      DbarAt (fun w => g w x) z ⁅g₂,g z x⁆)
    (hl : ∀ u v, g z ⁅u,v⁆ = ⁅g z u,g z v⁆) :
    let E := fun w => (g w).symm.trans (E₀ w)
    ∀ x : L, DzAt (fun w => E w x) z (E z ⁅g z A' - g₁,x⁆ - ⁅A,E z x⁆) ∧
      DbarAt (fun w => E w x) z (E z ⁅g z B' - g₂,x⁆ - ⁅B,E z x⁆) := by
  intro E x
  have he (a b c : L) :
      E₀ z ⁅a,(g z).symm x⁆ - ⁅b,E₀ z ((g z).symm x)⁆ + E₀ z (-(g z).symm ⁅c,x⁆) =
        E z ⁅g z a - c,x⁆ - ⁅b,E z x⁆ := by
    have h : (g z).symm ⁅g z a,x⁆ = ⁅a,(g z).symm x⁆ := by
      apply (g z).injective
      rw [LinearEquiv.apply_symm_apply,hl,LinearEquiv.apply_symm_apply]
    simp only [E,LinearEquiv.trans_apply,sub_lie,map_sub,h,map_neg]
    abel
  have ht := frame_velocity_apply (g := E₀) (a := fun v => E₀ z ⁅A',v⁆ - ⁅A,E₀ z v⁆)
    (b := fun v => E₀ z ⁅B',v⁆ - ⁅B,E₀ z v⁆) hE (inverse_frame_velocity hg x)
  rw [he,he] at ht
  exact ht

theorem precompose_adjoint_velocity
    (hE : ∀ x, DzAt (fun w => E₀ w x) z
        (E₀ z ⁅l₀ • A' + conj (μ*l₀) • B',x⁆ - ⁅A,E₀ z x⁆) ∧
      DbarAt (fun w => E₀ w x) z
        (E₀ z ⁅(μ*l₀) • A' + conj l₀ • B',x⁆ - ⁅B,E₀ z x⁆))
    (hg : ∀ x, DzAt (fun w => g w x) z ⁅g₁,g z x⁆ ∧
      DbarAt (fun w => g w x) z ⁅g₂,g z x⁆)
    (hl : ∀ u v, g z ⁅u,v⁆ = ⁅g z u,g z v⁆) :
    let E := fun w => (g w).symm.trans (E₀ w)
    ∀ x : L, DzAt (fun w => E w x) z
        (E z ⁅g z (l₀ • A' + conj (μ*l₀) • B') - g₁,x⁆ - ⁅A,E z x⁆) ∧
      DbarAt (fun w => E w x) z
        (E z ⁅g z ((μ*l₀) • A' + conj l₀ • B') - g₂,x⁆ - ⁅B,E z x⁆) :=
  precompose_frame_velocity hE hg hl

/-- The moving Higgs coefficient already includes the sign of the
connection. Its transported adjoint is taken in the new frame. -/
theorem precompose_higgs_velocity {q' : L} {τ' : L ≃ₛₗ[starRingEnd ℂ] L}
    (hτ : ∀ x, τ' (τ' x) = x)
    (hE : ∀ x, DzAt (fun w => E₀ w x) z
        (E₀ z ⁅l₀ • (B' + q') + conj (μ*l₀) • τ' q',x⁆ - ⁅A,E₀ z x⁆) ∧
      DbarAt (fun w => E₀ w x) z
        (E₀ z ⁅(μ*l₀) • (B' + q') + conj l₀ • τ' q',x⁆ - ⁅B,E₀ z x⁆))
    (hg : ∀ x, DzAt (fun w => g w x) z ⁅g₁,g z x⁆ ∧
      DbarAt (fun w => g w x) z ⁅g₂,g z x⁆)
    (hl : ∀ u v, g z ⁅u,v⁆ = ⁅g z u,g z v⁆) :
    let E := fun w => (g w).symm.trans (E₀ w)
    let Bz := g z (l₀ • B') - g₁
    let Bb := g z ((μ*l₀) • B') - g₂
    let q := g z (l₀ • q')
    let τ := fun x => g z (τ' ((g z).symm x))
    let Ψ := q + conj μ • τ q
    ∀ x : L, DzAt (fun w => E w x) z (E z ⁅Bz + Ψ,x⁆ - ⁅A,E z x⁆) ∧
      DbarAt (fun w => E w x) z (E z ⁅Bb + τ Ψ,x⁆ - ⁅B,E z x⁆) := by
  intro E Bz Bb q τ Ψ
  have hq : τ q = g z (conj l₀ • τ' q') := by
    unfold τ q
    rw [LinearEquiv.symm_apply_apply,map_smulₛₗ]
  have hψ : τ Ψ = τ q + μ • q := by
    unfold Ψ
    have h₂ : τ (τ q) = q := by
      unfold τ
      rw [LinearEquiv.symm_apply_apply,hτ,LinearEquiv.apply_symm_apply]
    change g z (τ' ((g z).symm (q + conj μ • τ q))) = _
    rw [map_add,map_smul,map_add,map_smulₛₗ,starRingEnd_self_apply,map_add,map_smul]
    exact congrArg (τ q + ·) (congrArg (μ • ·) h₂)
  have hz : g z (l₀ • (B' + q') + conj (μ*l₀) • τ' q') - g₁ = Bz + Ψ := by
    unfold Bz Ψ
    rw [hq]
    unfold q
    simp only [smul_add,map_add,map_smul,map_mul,mul_smul]
    abel
  have hb : g z ((μ*l₀) • (B' + q') + conj l₀ • τ' q') - g₂ = Bb + τ Ψ := by
    rw [hψ,hq]
    unfold Bb q
    simp only [smul_add,map_add,map_smul,mul_smul]
    abel
  have h := precompose_adjoint_velocity (E₀ := E₀) (g := g)
    (A' := B' + q') (B' := τ' q') (l₀ := l₀) (μ := μ) hE hg hl
  dsimp only at h
  rw [hz,hb] at h
  exact h

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
