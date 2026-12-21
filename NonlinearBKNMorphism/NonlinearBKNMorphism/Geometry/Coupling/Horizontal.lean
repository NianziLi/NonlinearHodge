import NonlinearBKNMorphism.Algebra.LieTheory.HamiltonianIdentity
import NonlinearBKNMorphism.Analysis.Bochner.Pointwise

/-!
# From the nonlinear BKN identity to the harmonic section identity

The horizontal vectors V and W are the lifts of v and Jv. The differential
of the section on those two vectors is given by adding the vertical
components p+q and i(p-q). We use the real convention of §3.1.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling

open Complex Bochner

variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [AddCommGroup T] [Module ℝ T]

/-- Proposition 3.1 in a single unitary direction, expressed in the
Hermitian vector space into which the four derivatives take values. -/
theorem horizontal_identity (p q : E) (V W : T) (ι : E →ₗ[ℝ] T)
    (ω : T →ₗ[ℝ] T →ₗ[ℝ] ℝ) (alt : ω.IsAlt)
    (res : ∀ x y, ω (ι x) (ι y) = (inner ℂ x y).im)
    (orthV : ∀ x, ω V (ι x) = 0) (orthW : ∀ x, ω W (ι x) = 0) :
    ‖p‖^2 - ‖q‖^2 = ω (V + ι (p + q)) (W + ι (I • (p - q))) - ω V W := by
  have orth : ω (ι (p + q)) W = 0 := by
    rw [← alt.neg W _, orthW, neg_zero]
  rw [map_add ω V _, LinearMap.add_apply, map_add, map_add, orth, orthV, res,
    inner_smul_right, I_mul_im, inner_add_left, inner_sub_right, inner_sub_right]
  have cross : (inner ℂ q p).re = (inner ℂ p q).re := by
    rw [← inner_conj_symm, conj_re]
  rw [add_re, sub_re, sub_re, cross, ← RCLike.re_to_complex, ← RCLike.re_to_complex,
    ← RCLike.re_to_complex, ← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner]
  ring

end NonlinearBKNMorphism.Coupling
