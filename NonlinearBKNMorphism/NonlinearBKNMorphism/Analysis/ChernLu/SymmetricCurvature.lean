import NonlinearBKNMorphism.Analysis.ChernLu.DiskPinching
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Infinitesimal isotropy of a Hermitian symmetric Lie triple system

Use the complex curvature tensor in the actual orthonormal coordinates.
Its real curvature operators act by skew derivations, hence their
exponentials preserve both length and holomorphic sectional curvature.
For noncompact type, vanishing sectional curvature means a commuting pair.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Schwarz Complex
open scoped InnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The symmetric-space curvature identities in real tangent directions.
The operator is the difference of the two complex curvature components.
The derivation identity expresses parallel curvature. In the Cartan
decomposition flatness follows from the squared norm of a bracket. -/
structure SymmetricCurvature (T : KahlerTensor V) where
  op : V →L[ℝ] V →L[ℝ] V →L[ℝ] V
  tensor : ∀ a b x y, ⟪y,op a b x⟫_ℂ = T.R a b x y - T.R b a x y
  skew : ∀ a b x y, (⟪x,op a b y⟫_ℂ + ⟪op a b x,y⟫_ℂ).re = 0
  parallel : ∀ a b x y z, op a b (op x y z) =
    op (op a b x) y z + op x (op a b y) z + op x y (op a b z)
  flat : ∀ x y, (⟪y,op x y x⟫_ℂ).re = 0 → op x y = 0

namespace SymmetricCurvature
variable {T : KahlerTensor V} (C : SymmetricCurvature T)

theorem complex (a b x : V) : C.op a b (I • x) = I • C.op a b x := by
  apply ext_inner_left ℂ
  intro y
  rw [C.tensor,inner_smul_right,C.tensor,T.symm₁ a b (I • x),T.symm₁ b a (I • x),
    T.mul₁,T.mul₁,T.symm₁ x b a,T.symm₁ x a b,mul_sub]

theorem bianchi (a b x : V) : C.op a b x = C.op a x b - C.op b x a := by
  apply ext_inner_left ℂ
  intro y
  rw [inner_sub_right,C.tensor,C.tensor,C.tensor,T.symm₁ a b x,T.symm₁ b a x,
    T.symm₁ b x a]
  ring

theorem holomorphic (x : V) :
    (⟪I • x,C.op (I • x) x x⟫_ℂ).re = 2 * T.K x x := by
  rw [C.tensor,T.mul₁,T.mul₂,T.symm₂ x x x (I • x),T.mul₂]
  simp [KahlerTensor.K]
  ring

/-- A vector transported by one fixed infinitesimal isotropy operator. -/
def Carried (a b : V) (f : ℝ → V) := ∀ t, HasDerivAt f (C.op a b (f t)) t

variable {C} {a b : V} {f g h : ℝ → V}

theorem Carried.mul_I (hf : C.Carried a b f) : C.Carried a b (fun t => I • f t) := by
  intro t
  rw [C.complex]
  exact (hf t).const_smul I

private theorem linear_deriv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y)
    {f : ℝ → X} {u : X} {t : ℝ} (hf : HasDerivAt f u t) :
    HasDerivAt (fun s => L (f s)) (L u) t :=
  L.hasFDerivAt.comp_hasDerivAt t hf

set_option synthInstance.maxSize 256 in
private theorem triple_deriv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] X →L[ℝ] X →L[ℝ] Y)
    {f g h : ℝ → X} {u v w : X} {t : ℝ}
    (hf : HasDerivAt f u t) (hg : HasDerivAt g v t) (hh : HasDerivAt h w t) :
    HasDerivAt (fun s => L (f s) (g s) (h s))
      (L u (g t) (h t) + L (f t) v (h t) + L (f t) (g t) w) t := by
  have hf' : HasDerivAt (fun s => L (f s)) (L u) t :=
    linear_deriv (Y := X →L[ℝ] X →L[ℝ] Y) L hf
  have hg' : HasDerivAt (fun s => L (f s) (g s)) (L u (g t) + L (f t) v) t :=
    hf'.clm_apply hg
  exact hg'.clm_apply hh

theorem Carried.triple (hf : C.Carried a b f) (hg : C.Carried a b g)
    (hh : C.Carried a b h) : C.Carried a b (fun t => C.op (f t) (g t) (h t)) := by
  intro t
  rw [C.parallel]
  exact triple_deriv C.op (hf t) (hg t) (hh t)

theorem Carried.const_inner (hf : C.Carried a b f) (hg : C.Carried a b g)
    (t : ℝ) : (⟪f t,g t⟫_ℂ).re = (⟪f 0,g 0⟫_ℂ).re := by
  have hd (s : ℝ) : HasDerivAt (fun u => (⟪f u,g u⟫_ℂ).re) 0 s := by
    have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((hf s).inner ℂ (hg s))
    simpa only [Complex.reCLM_apply,C.skew,Function.comp_def] using hh
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

theorem Carried.length (hf : C.Carried a b f) (t : ℝ) : ‖f t‖ = ‖f 0‖ := by
  have h := hf.const_inner hf t
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  change ((‖f t‖ : ℂ)^2).re = ((‖f 0‖ : ℂ)^2).re at h
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re] at h
  nlinarith [norm_nonneg (f t),norm_nonneg (f 0)]

theorem Carried.curvature (hf : C.Carried a b f) (t : ℝ) :
    T.K (f t) (f t) = T.K (f 0) (f 0) := by
  have h := hf.mul_I.const_inner (hf.mul_I.triple hf hf) t
  rw [C.holomorphic,C.holomorphic] at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h

theorem Carried.central (hf : C.Carried a b f) {x : V}
    (hx : C.op a b x = 0) (h0 : C.op (f 0) x = 0) (t : ℝ) : C.op (f t) x = 0 := by
  have hg : C.Carried a b (fun _ => x) := by
    intro u
    rw [hx]
    exact hasDerivAt_const _ _
  have h := hg.const_inner (hf.triple hg hf) t
  apply C.flat
  rw [h,h0]
  simp

variable (C) [FiniteDimensional ℂ V]

def orbit (a b v : V) (t : ℝ) : V := NormedSpace.exp (t • C.op a b) v

omit [FiniteDimensional ℂ V] in
@[simp] theorem orbit_zero (a b v : V) : C.orbit a b v 0 = v := by
  simp [orbit]

theorem carried_orbit (a b v : V) : C.Carried a b (C.orbit a b v) := by
  intro t
  have h := (hasDerivAt_exp_smul_const' (C.op a b) t).clm_apply (hasDerivAt_const t v)
  unfold orbit
  simpa using h

end SymmetricCurvature
end NonlinearBKNMorphism.ChernLu.Normal
