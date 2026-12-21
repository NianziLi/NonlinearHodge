import NonlinearBKNMorphism.Analysis.Bochner.Pointwise
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.NormNum

/-!
# A nontrivial check of the signs and normalization

Take the section u(z) = (z, 3z + conj z) over the first projection and
horizontal spaces {(z,z)}. The form is the sum of the area forms of
the base and of the difference coordinate. All four terms in the BKN
calculation are nonzero.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.ProductLine

open Complex
open scoped ComplexConjugate

def area : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ :=
  reLm.smulRight imLm - imLm.smulRight reLm

theorem area_eval (z w : ℂ) : area z w = z.re * w.im - z.im * w.re := rfl

def J : ℂ →ₗ[ℝ] ℂ := I • LinearMap.id

theorem J_eval (z : ℂ) : J z = I * z := rfl

theorem area_alt : area.IsAlt := by
  intro z
  rw [area_eval, mul_comm, sub_self]

theorem area_invariant (z w : ℂ) : area (J z) (J w) = area z w := by
  simp [area_eval, J_eval]
  ring

def base : ℂ × ℂ →ₗ[ℝ] ℂ := LinearMap.fst ℝ ℂ ℂ
def diff : ℂ × ℂ →ₗ[ℝ] ℂ := LinearMap.snd ℝ ℂ ℂ - base

def W : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ →ₗ[ℝ] ℝ :=
  area.compl₁₂ base base + area.compl₁₂ diff diff

theorem W_eval (x y : ℂ × ℂ) :
    W x y = area x.1 y.1 + area (x.2 - x.1) (y.2 - y.1) := rfl

def u : ℂ →L[ℝ] ℂ × ℂ :=
  (ContinuousLinearMap.id ℝ ℂ).prod
    ((3 : ℝ) • ContinuousLinearMap.id ℝ ℂ + conjCLE.toContinuousLinearMap)

def H (v : ℂ) : ℂ × ℂ := (v,v)
def vertical (w : ℂ) : ℂ × ℂ := (0,w)
def D (v : ℂ) : ℂ := (u v).2 - v
def e : Module.Basis (Fin 1) ℂ ℂ := Module.Basis.singleton _ _

theorem section_right (z : ℂ) : (u z).1 = z := rfl

theorem diagonal_connection (z : ℂ) :
    normSq e area J (part10 J D) - normSq e area J (part01 J D) =
      contraction e (pull W (fderiv ℝ u z) - pull W H) := by
  rw [u.hasFDerivAt.fderiv]
  refine pointwise_identity J area ?_ area_invariant area_alt e W ?_
    vertical u H D ?_ ?_ ?_
  · intro a
    rw [J_eval, J_eval, ← mul_assoc, I_mul_I, neg_one_mul]
  · intro a
    rw [W_eval, area_alt.self_eq_zero, area_alt.self_eq_zero, add_zero]
  · intro a
    apply Prod.ext
    · exact (section_right a).trans (add_zero _).symm
    · change (u a).2 = a + ((u a).2 - a)
      abel
  · intro a b
    simp [W_eval, vertical]
  · intro a b
    simp [W_eval, vertical, H]

theorem four_terms (z : ℂ) :
    normSq e area J (part10 J D) = 4 ∧ normSq e area J (part01 J D) = 1 ∧
    contraction e (pull W (fderiv ℝ u z)) = 4 ∧ contraction e (pull W H) = 1 := by
  rw [u.hasFDerivAt.fderiv]
  norm_num [normSq, part10, part01, D, u, J_eval, area_eval, contraction,
    pull, W_eval, H, e, Complex.mul_re, Complex.mul_im]

end NonlinearBKNMorphism.Bochner.ProductLine
