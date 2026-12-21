import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The pointwise nonlinear Bochner–Kodaira–Nakano identity

The computation uses real tangent spaces. A complex basis `e` specifies the
Hermitian base metric by declaring the vectors `e i, I • e i` orthonormal
over the reals. The complex vertical structure `J` can vary with the point.
No adapted coordinate change on the total space is necessary.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Complex
variable {n : ℕ} {B V T : Type*}
    [AddCommGroup B] [Module ℂ B]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup T] [Module ℝ T]

/-- The contraction of a real two-form in a unitary frame. -/
def contraction (e : Module.Basis (Fin n) ℂ B) (α : B → B → ℝ) : ℝ :=
  ∑ i, α (e i) (I • e i)

/-- Evaluation of the pullback at a point. -/
def pull (W : T →ₗ[ℝ] T →ₗ[ℝ] ℝ) (F : B → T) (a b : B) : ℝ :=
  W (F a) (F b)

/-- The (1,0) component of the vertical differential in real notation. -/
def part10 (J : V →ₗ[ℝ] V) (D : B → V) (v : B) : V :=
  (2 : ℝ)⁻¹ • (D v - J (D (I • v)))

/-- The (0,1) component of the vertical differential in real notation. -/
def part01 (J : V →ₗ[ℝ] V) (D : B → V) (v : B) : V :=
  (2 : ℝ)⁻¹ • (D v + J (D (I • v)))

/-- Squared norm of a pure-type vertical-valued one-form. The metric
of a real vector `v` is `ω(v,Jv)`. Each complex direction occurs once. -/
def normSq (e : Module.Basis (Fin n) ℂ B) (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (J : V →ₗ[ℝ] V) (A : B → V) : ℝ :=
  ∑ i, ω (A (e i)) (J (A (e i)))

variable (J : V →ₗ[ℝ] V) (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)

/-- Splitting a real differential into its complex-linear and
complex-antilinear components. -/
theorem split_parts (D : B → V) (v : B) :
    part10 J D v + part01 J D v = D v := by
  unfold part10 part01
  module

theorem parts_rotate [Module ℝ B] (hJ : ∀ a, J (J a) = -a) (D : B →ₗ[ℝ] V) (v : B) :
    part10 J D (I • v) = J (part10 J D v) ∧
    part01 J D (I • v) = -J (part01 J D v) := by
  simp only [part10, part01, smul_smul, I_mul_I, neg_smul, one_smul, map_neg,
    map_add, map_sub, map_smul, hJ]
  constructor <;> module

/-- The signs and factors of two can be checked on a single complex line. -/
theorem line_identity (hJ : ∀ a, J (J a) = -a)
    (inv : ∀ a b, ω (J a) (J b) = ω a b)
    (alt : ω.IsAlt) (a b : V) :
    let p := (2 : ℝ)⁻¹ • (a - J b)
    let q := (2 : ℝ)⁻¹ • (a + J b)
    ω p (J p) - ω q (J q) = ω a b := by
  dsimp only
  simp only [map_smul, map_add, map_sub, map_neg, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, smul_eq_mul, hJ, inv]
  rw [← alt.neg a b]
  ring

/-- The vertical contribution to the pullback. This statement still
applies to a real differential not commuting with the complex structures. -/
theorem vertical_identity (hJ : ∀ a, J (J a) = -a)
    (inv : ∀ a b, ω (J a) (J b) = ω a b) (alt : ω.IsAlt)
    (e : Module.Basis (Fin n) ℂ B) (D : B → V) :
    normSq e ω J (part10 J D) - normSq e ω J (part01 J D) =
      contraction e (pull ω D) := by
  unfold normSq contraction
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    line_identity J ω hJ inv alt (D (e i)) (D (I • e i))

omit [AddCommGroup B] [Module ℂ B] in
/-- Equation (pullback_orthog). The map `ι` includes the vertical tangent
space in the total tangent space. Only the mixed block of `W` vanishes. -/
theorem pullback_orthogonal (W : T →ₗ[ℝ] T →ₗ[ℝ] ℝ) (altW : W.IsAlt)
    (ι : V → T) (du H : B → T) (D : B → V)
    (decomp : ∀ v, du v = H v + ι (D v))
    (restricts : ∀ a b, W (ι a) (ι b) = ω a b)
    (orth : ∀ a b, W (H a) (ι b) = 0) :
    pull W du - pull W H = pull ω D := by
  funext a b
  simp only [Pi.sub_apply, pull, decomp, map_add, LinearMap.add_apply, restricts, orth]
  rw [← altW.neg (H b) (ι (D a)), orth, neg_zero]
  ring

/-- Proposition 3.1 at a point, on the real exact sequence of tangent spaces.
`D` is the vertical component of `du`. The ambient form can have an arbitrary
horizontal block. The proof also permits noncompact, non-Kähler bases. -/
theorem pointwise_identity (hJ : ∀ a, J (J a) = -a)
    (inv : ∀ a b, ω (J a) (J b) = ω a b) (alt : ω.IsAlt)
    (e : Module.Basis (Fin n) ℂ B) (W : T →ₗ[ℝ] T →ₗ[ℝ] ℝ) (altW : W.IsAlt)
    (ι : V → T) (du H : B → T) (D : B → V)
    (decomp : ∀ v, du v = H v + ι (D v))
    (restricts : ∀ a b, W (ι a) (ι b) = ω a b)
    (orth : ∀ a b, W (H a) (ι b) = 0) :
    normSq e ω J (part10 J D) - normSq e ω J (part01 J D) =
      contraction e (pull W du - pull W H) := by
  rw [pullback_orthogonal ω W altW ι du H D decomp restricts orth]
  exact vertical_identity J ω hJ inv alt e D

end NonlinearBKNMorphism.Bochner
