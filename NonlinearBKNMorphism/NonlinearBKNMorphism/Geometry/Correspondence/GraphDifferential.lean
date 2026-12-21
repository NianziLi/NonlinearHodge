import NonlinearBKNMorphism.Analysis.Integration.HorizontalTrace
import NonlinearBKNMorphism.Cohomology.Transgression.Parallel

/-!
# The differential of the sum of the two comoments

Evaluate the one-form on a constant base vector in an adapted chart.
The two functions may live on different manifolds. After restriction to
the graph the ordinary chain rule differentiates both components. In
orthogonal lifts the tangential part of each split Hamiltonian cancels
against the other one.
-/

noncomputable section
namespace NonlinearBKNMorphism
open MeasureTheory Filter Coupling Transgression
open scoped Manifold Topology

section Differential
variable {X Z E F B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Z] [ChartedSpace F Z]

/-- Compute the derivative using only a germ of the coordinate formula.
No formula for the derivative of the coordinate change is required. -/
theorem graph_differential {x : X} {f : X → Z} {c : X → E}
    {a : E → B →L[ℝ] ℝ} {h : X → ℝ} {k : Z → ℝ} (w : B)
    (hc : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) c x)
    (hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) f x)
    (ha : DifferentiableAt ℝ a (c x))
    (hh : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ) h x)
    (hk : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ) k (f x))
    (he : ∀ᶠ y in 𝓝 x, a (c y) w = h y + k (f y))
    (u : TangentSpace 𝓘(ℝ,E) x) :
    fderiv ℝ a (c x) (mvfderiv 𝓘(ℝ,E) c x u) w =
      mvfderiv 𝓘(ℝ,E) h x u +
        mvfderiv 𝓘(ℝ,F) k (f x) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x u) := by
  let eval (y : E) := a y w
  have hd : HasFDerivAt eval ((fderiv ℝ a (c x)).flip w) (c x) := by
    simpa using! ha.hasFDerivAt.clm_apply (hasFDerivAt_const w (c x))
  have he' : eval ∘ c =ᶠ[𝓝 x] h + k ∘ f := he
  have eq := he'.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ))
  rw [mfderiv_comp x (mdifferentiableAt_iff_differentiableAt.mpr hd.differentiableAt) hc,
    mfderiv_eq_fderiv, hd.fderiv] at eq
  change _ = mvfderiv 𝓘(ℝ,E) (h + k ∘ f) x at eq
  rw [mvfderiv_add hh (hk.comp x hf)] at eq
  have eq' := DFunLike.congr_fun eq u
  unfold mvfderiv at eq'
  rw [mfderiv_comp x hk hf] at eq'
  exact eq'

end Differential

namespace Transgression
variable {E L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [LieRing L] [LieAlgebra ℂ L] [Module ℝ L]
  (d : Direction E L) (F : Submodule ℂ E) [F.HasOrthogonalProjection]

theorem normal_symp {u : E} (hu : u ∈ Fᗮ) (z : E) :
    symp u z = symp u (Fᗮ.starProjection z) := by
  rw [Submodule.starProjection_orthogonal, sub_apply, ContinuousLinearMap.id_apply, symp, symp,
    inner_sub_right, (Submodule.mem_orthogonal' _ _).mp hu _ (F.starProjection_apply_mem _),
    sub_zero]

theorem field_projections {c : Components E}
    (ht : c.t = Fᗮ.starProjection (d.ev d.theta))
    (hb : c.b = Fᗮ.starProjection (d.ev d.thetaBar)) :
    Fᗮ.starProjection (d.ev d.kx) = realK c ∧
    Fᗮ.starProjection (d.ev d.ky) = imagK c := by
  have hx : d.kx = d.thetaBar - d.theta := by
    unfold Direction.kx Direction.thetaBar Direction.theta
    abel
  have hy : d.ky = -(Complex.I • (d.theta + d.thetaBar)) := by
    simp only [Direction.ky, Direction.thetaBar, Direction.theta, smul_add, smul_neg, smul_smul,
      Complex.I_mul_I, neg_one_smul]
    abel
  simp only [hx, hy, realK, imagK, ht, hb, map_add, map_sub, map_neg, map_smul, and_self]

/-- The antisymmetrized sum of horizontal and vertical derivatives on
the graph. The horizontal parts cancel by conjugation of pseudo-curvature. -/
theorem normal_harmonic_pair {c : Components E}
    (ht : c.t = Fᗮ.starProjection (d.ev d.theta))
    (hb : c.b = Fᗮ.starProjection (d.ev d.thetaBar))
    (hr : realA c ∈ Fᗮ) (hi : imagA c ∈ Fᗮ)
    (hp : d.Preserves) (hz : d.pseudoDouble = 0) :
    (alongX d + symp (realA c) (d.ev d.ky)) -
    (alongY d + symp (imagA c) (d.ev d.kx)) = -(c.conjugateEnergy - c.energy) / 2 := by
  rw [normal_symp F hr, normal_symp F hi, (field_projections d F ht hb).1,
    (field_projections d F ht hb).2, parallel_of_harmonic d hp hz, normal_cross]
  ring

end Transgression
end NonlinearBKNMorphism
