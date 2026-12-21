import NonlinearBKNMorphism.Examples.Projective537Trace

/-!
# Separation of projective lines by Rayleigh quotients

Testing the quotient against rank-one maps recovers the line spanned by
a representative. In finite dimension, continuity of these tests gives
the Hausdorff property for the quotient topology.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Projective537

open scoped LinearAlgebra.Projectivization InnerProductSpace ComplexConjugate

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- The scalar compressions of the endomorphisms determine a line. -/
theorem rayleigh_injective :
    Function.Injective (fun p : ℙ ℂ G => fun T : G →ₗ[ℂ] G => rayleigh T p) := by
  intro p q h
  refine (Projectivization.mk_rep p).symm.trans (Eq.trans ?_ (Projectivization.mk_rep q))
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨conj (⟪p.rep, q.rep⟫_ℂ / (‖q.rep‖ : ℂ)^2), ext_inner_right ℂ fun v => ?_⟩
  have he := congrFun h ((innerSL ℂ p.rep).toLinearMap.smulRight v)
  change ⟪p.rep, ⟪p.rep,p.rep⟫_ℂ • v⟫_ℂ / (‖p.rep‖ : ℂ)^2 =
      ⟪q.rep, ⟪p.rep,q.rep⟫_ℂ • v⟫_ℂ / (‖q.rep‖ : ℂ)^2 at he
  have hp : (‖p.rep‖ : ℂ)^2 ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr p.rep_ne_zero))
  rw [inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K] at he
  change (‖p.rep‖ : ℂ)^2 * ⟪p.rep,v⟫_ℂ / (‖p.rep‖ : ℂ)^2 = _ at he
  rw [mul_div_cancel_left₀ _ hp] at he
  rw [inner_smul_left, starRingEnd_self_apply, he]
  ring

theorem projective_t2 [FiniteDimensional ℂ G] : T2Space (ℙ ℂ G) :=
  T2Space.of_injective_continuous rayleigh_injective (continuous_pi continuous_rayleigh)

end NonlinearBKNMorphism.Subbundles.Projective537
