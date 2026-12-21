import NonlinearBKNMorphism.Geometry.HarmonicMetrics.PolynomialOrbitRepresentation

/-! Proposition 5.22. Translate the subspace condition from a matrix of
independent columns to the tests on polynomial representations. -/

noncomputable section
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates
open Matrix Module
open scoped Matrix.Norms.Frobenius

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.RegularOrbit

set_option maxHeartbeats 2400000

variable {Γ G : Type*} [Group Γ] [Group G] {n : ℕ}

theorem coordinates_of_stable (ρ : Γ →* G)
    (A : G →* Matrix (Fin n) (Fin n) ℂ) (W : Submodule ℂ (Fin n → ℂ))
    (hs : ∀ γ, ∀ v ∈ W, (A (ρ γ)).mulVec v ∈ W) :
    ∃ (k : ℕ) (C : Matrix (Fin n) (Fin k) ℂ),
      Function.Injective C.mulVec ∧
      (∀ γ, ∃ L : Matrix (Fin k) (Fin k) ℂ, A (ρ γ) * C = C * L ∧ IsUnit L) ∧
      ∀ v, v ∈ W ↔ ∃ z, C.mulVec z = v := by
  let k := finrank ℂ W
  let b : W ≃ₗ[ℂ] (Fin k → ℂ) := (finBasis ℂ W).equivFun
  let C := LinearMap.toMatrix' (W.subtype.comp b.symm.toLinearMap)
  have hC (z : Fin k → ℂ) : C.mulVec z = (b.symm z).val :=
    LinearMap.toMatrix'_mulVec _ _
  have hinj : Function.Injective C.mulVec := by
    intro z u h
    rw [hC,hC] at h
    exact b.symm.injective (Subtype.ext h)
  let D (γ : Γ) : W →ₗ[ℂ] W :=
    ((A (ρ γ)).mulVecLin.comp W.subtype).codRestrict W (fun v => hs γ _ v.property)
  let L (γ : Γ) :=
    LinearMap.toMatrix' (b.toLinearMap.comp ((D γ).comp b.symm.toLinearMap))
  have hL (γ : Γ) : A (ρ γ) * C = C * L γ := by
    apply Matrix.mulVec_injective
    funext z
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hC,hC]
    unfold L
    rw [LinearMap.toMatrix'_mulVec]
    change _ = (b.symm (b (D γ (b.symm z)))).val
    rw [b.symm_apply_apply]
    rfl
  refine ⟨k,C,hinj,?_,?_⟩
  · intro γ
    refine ⟨L γ,hL γ,IsUnit.of_mul_eq_one (L γ⁻¹) ?_⟩
    have he : C * (L γ * L γ⁻¹) = C * (1 : Matrix (Fin k) (Fin k) ℂ) := by
      rw [← Matrix.mul_assoc,← hL,Matrix.mul_assoc,← hL,← Matrix.mul_assoc,
        ← map_mul,← map_mul,mul_inv_cancel,map_one,map_one,Matrix.one_mul,Matrix.mul_one]
    apply Matrix.mulVec_injective
    funext y
    apply hinj
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,he]
  · intro v
    constructor
    · intro hv
      exact ⟨b ⟨v,hv⟩,by rw [hC,b.symm_apply_apply]⟩
    · rintro ⟨z,rfl⟩
      rw [hC]
      exact (b.symm z).property

theorem invariant_velocity (ρ : Γ →* G) (g : ℝ → G)
    (A : G →* Matrix (Fin n) (Fin n) ℂ)
    (hc : ∀ k (C : Matrix (Fin n) (Fin k) ℂ), Function.Injective C.mulVec →
      (∀ γ, ∃ L : Matrix (Fin k) (Fin k) ℂ, A (ρ γ) * C = C * L ∧ IsUnit L) →
      ∃ M : Matrix (Fin k) (Fin k) ℂ,
        HasDerivAt (fun t => A (g t) * C) (C * M) 0)
    (W : Submodule ℂ (Fin n → ℂ)) (hs : ∀ γ, ∀ v ∈ W, (A (ρ γ)).mulVec v ∈ W)
    (v : Fin n → ℂ) (hv : v ∈ W) :
    ∃ w ∈ W, HasDerivAt (fun t => (A (g t)).mulVec v) w 0 := by
  obtain ⟨k,C,hi,hl,hw⟩ := coordinates_of_stable ρ A W hs
  obtain ⟨M,hm⟩ := hc k C hi hl
  obtain ⟨z,rfl⟩ := (hw v).mp hv
  let E : Matrix (Fin n) (Fin k) ℂ →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun B => B.mulVec z
      map_add' := fun B D => Matrix.add_mulVec B D z
      map_smul' := fun c B => Matrix.smul_mulVec c B z }
  refine ⟨(C*M).mulVec z,(hw _).mpr ⟨M.mulVec z,Matrix.mulVec_mulVec _ _ _⟩,?_⟩
  simp only [Matrix.mulVec_mulVec]
  exact (E.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hm

/-- It suffices to verify the invariant column test supplied by
harmonic logarithmic derivatives, in each polynomial representation. -/
theorem jointZariskiCriterion {r s : ℕ}
    (ρ : Γ →* LinearUnits r × LinearUnits s)
    (g : ℝ → LinearUnits r × LinearUnits s)
    (h₀ : g 0 = 1) (hm : ∀ t u, g (t+u) = g t * g u)
    (hd : ∀ i, DifferentiableAt ℝ (fun t => productEntries (g t) i) 0)
    (hc : ∀ n (A : (LinearUnits r × LinearUnits s) →* Matrix (Fin n) (Fin n) ℂ),
      (∀ i j, IsPoly productEntries (fun y => A y i j)) →
      ∀ k (C : Matrix (Fin n) (Fin k) ℂ), Function.Injective C.mulVec →
      (∀ γ, ∃ L : Matrix (Fin k) (Fin k) ℂ, A (ρ γ) * C = C * L ∧ IsUnit L) →
      ∃ M : Matrix (Fin k) (Fin k) ℂ,
        HasDerivAt (fun t => A (g t) * C) (C * M) 0)
    (t : ℝ) : g t ∈ productZarClosure (Set.range ρ) :=
  joint_closure_of_invariance ρ g h₀ hm hd
    (fun n A hA => invariant_velocity ρ g A (hc n A hA)) t

end ComplexFiberBundle.Geometry.HarmonicMetrics.RegularOrbit
end
