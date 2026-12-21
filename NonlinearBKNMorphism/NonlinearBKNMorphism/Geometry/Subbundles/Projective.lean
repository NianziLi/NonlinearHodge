import NonlinearBKNMorphism.Analysis.Bochner.Energy
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Degree of a line subbundle

In a local projective chart let v be a nonvanishing representative of
the tautological line. The connection on that line is computed by
orthogonally projecting the ambient connection. The dual frame has the
negative connection coefficient. Pullback along u is treated by real
differentiation, so no holomorphicity of the section is required.
-/
noncomputable section
namespace NonlinearBKNMorphism.Subbundles

open MeasureTheory Filter ContinuousAlternatingMap
open scoped Topology

variable {B P E : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [NormedSpace ℝ B] [NormedAddCommGroup B] in
/-- Pulling the tautological line back along the associated section
recovers the original line, fiber by fiber. -/
theorem tautological (L : B → Submodule ℂ E) (r : ∀ b, Module.finrank ℂ (L b) = 1) :
    (fun b => (Projectivization.mk'' (L b) (r b)).submodule) = L :=
  funext fun b => Projectivization.submodule_mk'' (L b) (r b)

/-- Scalar connection form of the span of v, obtained by orthogonal
projection of dv + Dv onto v. For ambient complex connections, D x w
is the ambient connection matrix at x acting on w. -/
def projectedConnection (D : P → E → (P →L[ℝ] E)) (v : P → E) (x : P) :
    P [⋀^Fin 1]→L[ℝ] ℂ :=
  .ofSubsingleton _ _ _ (0 : Fin 1)
    ((‖v x‖ ^ 2)⁻¹ • ((innerSL ℂ (v x)).restrictScalars ℝ).comp
      (fderiv ℝ v x + D x (v x)))

theorem projectedConnection_apply (D : P → E → (P →L[ℝ] E)) (v : P → E) (x : P)
    (w : Fin 1 → P) :
    projectedConnection D v x w =
      (‖v x‖ ^ 2)⁻¹ • inner ℂ (v x) (fderiv ℝ v x (w 0) + D x (v x) (w 0)) :=
  rfl

/-- The residual derivative is orthogonal to the tautological line. -/
theorem projected_residual (D : P → E → (P →L[ℝ] E)) (v : P → E) {x : P}
    (hv : v x ≠ 0) (w : Fin 1 → P) :
    inner ℂ (v x) (fderiv ℝ v x (w 0) + D x (v x) (w 0) -
      projectedConnection D v x w • v x) = 0 := by
  rw [inner_sub_right, inner_smul_right, projectedConnection_apply,
    inner_self_eq_norm_sq_to_K, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_pow]
  have h : (‖v x‖ : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast norm_ne_zero_iff.mpr hv)
  rw [mul_right_comm]
  change _ - ((‖v x‖ : ℂ) ^ 2)⁻¹ * (‖v x‖ : ℂ) ^ 2 * _ = 0
  rw [inv_mul_cancel₀ h, one_mul, sub_self]

/-- The line spanned by v ∘ u, with the connection induced from u*D. -/
def lineConnection (D : P → E → (P →L[ℝ] E)) (v : P → E) (u : B → P) :=
  projectedConnection (fun x w => (D (u x) w).comp (fderiv ℝ u x)) (v ∘ u)

/-- Naturality of orthogonal projection for a smooth pullback. -/
theorem projected_pullback (D : P → E → (P →L[ℝ] E)) (v : P → E) (u : B → P)
    {x : B} (hv : DifferentiableAt ℝ v (u x)) (hu : DifferentiableAt ℝ u x) :
    lineConnection D v u x =
      (projectedConnection D v (u x)).compContinuousLinearMap (fderiv ℝ u x) := by
  ext w
  change projectedConnection _ (v ∘ u) x w =
    projectedConnection D v (u x) ((fderiv ℝ u x) ∘ w)
  rw [projectedConnection_apply, projectedConnection_apply, fderiv_comp x hv hu]
  rfl

/-- The dual coefficient follows from preservation of the evaluation
pairing on the frame and its dual. -/
theorem dual_coefficient (a b : P [⋀^Fin 1]→L[ℝ] ℂ)
    (h : ∀ w, a w + b w = 0) : b = (-1 : ℝ) • a := by
  ext w
  change b w = (-1 : ℝ) • a w
  simp only [neg_smul, one_smul]
  exact (add_eq_zero_iff_neg_eq.mp (h w)).symm

/-- The actual curvature calculation for O(1) in the dual frame. -/
theorem dual_curvature_pullback (D : P → E → (P →L[ℝ] E)) (v : P → E) (u : B → P)
    {x : B} (hv : ContDiffAt ℝ 1 v (u x)) (hu : ContDiffAt ℝ 2 u x)
    (hA : DifferentiableAt ℝ (projectedConnection D v) (u x)) :
    (extDeriv ((-1 : ℝ) • projectedConnection D v) (u x)).compContinuousLinearMap
        (fderiv ℝ u x) = -extDeriv (lineConnection D v u) x := by
  have eq : lineConnection D v u =ᶠ[𝓝 x]
      fun y => (projectedConnection D v (u y)).compContinuousLinearMap (fderiv ℝ u y) := by
    filter_upwards [hu.eventually (by simp), hu.continuousAt (hv.eventually (by simp))] with y hy h
    change ContDiffAt ℝ 1 v (u y) at h
    exact projected_pullback D v u (h.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
  rw [eq.extDeriv_eq, extDeriv_pullback hA hu (by simp), extDeriv_smul, neg_smul, one_smul]
  rfl

/-- Real Chern form from the scalar curvature in a dual or primal frame. -/
def chernForm (A : P → P [⋀^Fin 1]→L[ℝ] ℂ) (x a b : P) : ℝ :=
  -(extDeriv A x ![a,b]).im / (2 * Real.pi)

theorem chern_pullback (D : P → E → (P →L[ℝ] E)) (v : P → E) (u : B → P)
    {x : B} (hv : ContDiffAt ℝ 1 v (u x)) (hu : ContDiffAt ℝ 2 u x)
    (hA : DifferentiableAt ℝ (projectedConnection D v) (u x)) (a b : B) :
    chernForm ((-1 : ℝ) • projectedConnection D v) (u x)
      (fderiv ℝ u x a) (fderiv ℝ u x b) = -chernForm (lineConnection D v u) x a b := by
  have e := congrArg (fun A : B [⋀^Fin 2]→L[ℝ] ℂ => A ![a,b])
    (dual_curvature_pullback D v u hv hu hA)
  have w : fderiv ℝ u x ∘ ![a,b] = ![fderiv ℝ u x a, fderiv ℝ u x b] := by
    funext i
    fin_cases i <;> rfl
  change extDeriv _ _ (fderiv ℝ u x ∘ ![a,b]) = -extDeriv _ _ ![a,b] at e
  rw [w] at e
  simp only [chernForm, e, Complex.neg_im, neg_div, neg_neg]

variable {S : Type*} [MeasurableSpace S] [Module ℂ B] {n : ℕ}

/-- Lemma 4.25 for curvature representatives. The local data may vary
with the base point. The chart origin corresponds to that point.
The volume, frame and normalization are those of Bochner.degree. -/
theorem deg_line_subbundle (μ : Measure S) (e : S → Module.Basis (Fin n) ℂ B)
    (D : S → P → E → (P →L[ℝ] E)) (v : S → P → E) (u : S → B → P)
    (hv : ∀ s, ContDiffAt ℝ 1 (v s) (u s 0)) (hu : ∀ s, ContDiffAt ℝ 2 (u s) 0)
    (hA : ∀ s, DifferentiableAt ℝ (projectedConnection (D s) (v s)) (u s 0)) :
    Bochner.degree μ e (fun s a b =>
      chernForm ((-1 : ℝ) • projectedConnection (D s) (v s)) (u s 0)
        (fderiv ℝ (u s) 0 a) (fderiv ℝ (u s) 0 b)) =
    -Bochner.degree μ e (fun s => chernForm (lineConnection (D s) (v s) (u s)) 0) := by
  have h := fun s => chern_pullback (D s) (v s) (u s) (hv s) (hu s) (hA s)
  simp only [Bochner.degree, Bochner.contraction, h, Finset.sum_neg_distrib,
    neg_div, integral_neg]

end NonlinearBKNMorphism.Subbundles
