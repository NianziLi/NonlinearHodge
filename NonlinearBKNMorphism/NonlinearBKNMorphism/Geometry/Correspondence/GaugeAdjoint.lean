import NonlinearBKNMorphism.Geometry.Correspondence.FaithfulFundamental
import NonlinearBKNMorphism.Geometry.Correspondence.LieHomBracket

/-!
# Derivatives of the adjoint representation

The differential of a moving conjugation on the Lie algebra is the
sum of the derivative of its argument and a bracket with the left
logarithmic derivative. We also record skew symmetry by the faithful
left action on the group itself.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated

open VectorField Global Filter
open scoped Manifold ContDiff Topology

variable {G E B : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

local notation "JE" => 𝓘(ℝ,E)
local notation "JB" => 𝓘(ℝ,B)

theorem adjoint_mul_apply (g h : G) (a : E) :
    adjoint E (g * h) a = adjoint E g (adjoint E h a) := by
  have he : (conjugate g) ∘ (conjugate h) = conjugate (g*h) := by
    funext k
    change g * (h * k * h⁻¹) * g⁻¹ = g * h * k * (g * h)⁻¹
    rw [mul_inv_rev]
    simp only [mul_assoc]
  have hd := mfderiv_comp 1 (f := conjugate h) (g := conjugate g)
    ((conjugate_smooth (E := E) g).mdifferentiable (by simp) _)
    ((conjugate_smooth (E := E) h).mdifferentiable (by simp) _)
  rw [he] at hd
  have e : adjoint E (g * h) a =
      D E E (conjugate g) (conjugate h 1) (adjoint E h a) :=
    DFunLike.congr_fun hd a
  rw [map_one] at e
  exact e

theorem adjoint_commutator (g : G) (a b : E) :
    adjoint E g (commutator G a b) = commutator G (adjoint E g a) (adjoint E g b) :=
  map_commutator (conjugate g) (conjugate_smooth (E := E) g) a b

theorem derivative_adjoint (g : G) (b a : E) :
    D E E (fun h : G => adjoint E h b) g a =
      adjoint E g (commutator G (D E E (fun k : G => g⁻¹ * k) g a) b) := by
  let A := fun h : G => adjoint E h b
  let L := fun h : G => g⁻¹ * h
  have hs : ContMDiff JE JE ∞ L := contMDiff_const.mul contMDiff_id
  have hd : MDifferentiable JE JE A :=
    (smooth_adjoint_apply (K := G) b).mdifferentiable (by simp)
  have he : (adjoint E g) ∘ (A ∘ L) = A := by
    funext h
    change adjoint E g (adjoint E (g⁻¹*h) b) = adjoint E h b
    rw [← adjoint_mul_apply,mul_inv_cancel_left]
  have hL := hs.mdifferentiable (by simp) g
  have h := mfderiv_comp g (f := A ∘ L) (g := adjoint E g)
    ((adjoint E g).differentiable.mdifferentiable _) ((hd _).comp g hL)
  rw [he,mfderiv_comp g (hd _) hL,mfderiv_eq_fderiv,(adjoint E g).hasFDerivAt.fderiv,
    show L g = 1 by exact inv_mul_cancel g] at h
  exact DFunLike.congr_fun h a

variable [FiniteDimensional ℝ E]

theorem commutator_swap (a b : E) :
    commutator G a b = -commutator G b a := by
  have hf : ∀ g h : G, (∀ k : G, g • k = h • k) → g = h := by
    intro g h h₀
    simpa only [smul_eq_mul,mul_one] using h₀ 1
  apply fundamental_injective (E := E) (V := E) hf
  funext k
  change fundamental G E E k (commutator G a b) = fundamental G E E k (-commutator G b a)
  rw [map_neg,← mlieBracket_fundamental,← mlieBracket_fundamental]
  exact mlieBracket_swap_apply

theorem moving_adjoint {g : B → G} {v : B → E} {s : B}
    (hg : ContMDiffAt JB JE ∞ g s) (hv : DifferentiableAt ℝ v s) (a : B) :
    fderiv ℝ (fun t => adjoint E (g t) (v t)) s a =
      adjoint E (g s) (fderiv ℝ v s a + commutator G
        (D E E (fun x => (g s)⁻¹ * x) (g s) (D B E g s a)) (v s)) := by
  let A := fun t => adjoint E (g t)
  have hs : ContDiffAt ℝ ∞ A s := by
    rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
    intro b
    exact (contMDiffAt_iff_contDiffAt.mp
      (((smooth_adjoint_apply (K := G) b) (g s)).comp s hg)).contDiffWithinAt
  have h := (hs.differentiableAt (by simp)).hasFDerivAt
  have h₁ : fderiv ℝ (fun t => A t (v t)) s a =
      A s (fderiv ℝ v s a) + fderiv ℝ (fun t => A t (v s)) s a := by
    erw [(h.clm_apply hv.hasFDerivAt).fderiv,
      (h.clm_apply (hasFDerivAt_const (v s) s)).fderiv]
    simp
  let j (r : G) := adjoint E r (v s)
  have he := mfderiv_comp s (f := g) (g := j)
    ((smooth_adjoint_apply (K := G) (v s)).mdifferentiable (by simp) _) (hg.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  have h₂ : fderiv ℝ (fun t => A t (v s)) s a = D E E j (g s) (D B E g s a) :=
    DFunLike.congr_fun he a
  refine h₁.trans ?_
  rw [h₂,map_add]
  exact congrArg (A s (fderiv ℝ v s a) + ·) (derivative_adjoint _ _ _)

end NonlinearBKNMorphism.Coupling.Associated
