import NonlinearBKNMorphism.Cohomology.Sections.ExactForms
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The metric current of a Hermitian line

In a local frame the connection is d + A, with dh = 2h Re A. Its
covariant derivative is denoted by Df. Differentiating h Im(f̄ Df)
produces the energy form plus the imaginary curvature term.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.Line

open Complex Filter Topology
open scoped Manifold ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def covariant (f : E → ℂ) (A : E → E →L[ℝ] ℂ) (x : E) : E →L[ℝ] ℂ :=
  fderiv ℝ f x + f x • A x

def currentAt (t : ℝ) (z : ℂ) (L : E →L[ℝ] ℂ) : E →L[ℝ] ℝ :=
  t • (imCLM.comp (conj z • L))

theorem currentAt_apply (t : ℝ) (z : ℂ) (L : E →L[ℝ] ℂ) (v : E) :
    currentAt t z L v = t * (conj z * L v).im := rfl

variable {h : E → ℝ} {f : E → ℂ} {A : E → E →L[ℝ] ℂ} {x : E}

theorem covariant_smooth (hf : ContDiffAt ℝ ∞ f x) (hA : ContDiffAt ℝ ∞ A x) :
    ContDiffAt ℝ ∞ (covariant f A) x :=
  (hf.fderiv_right (m := ∞) (by simp)).add (hf.smul hA)

def current (h : E → ℝ) (f : E → ℂ) (A : E → E →L[ℝ] ℂ) (x : E) : E →L[ℝ] ℝ :=
  currentAt (h x) (f x) (covariant f A x)

theorem current_smooth (hh : ContDiffAt ℝ ∞ h x) (hf : ContDiffAt ℝ ∞ f x)
    (hA : ContDiffAt ℝ ∞ A x) : ContDiffAt ℝ ∞ (current h f A) x :=
  hh.smul (contDiffAt_const.clm_comp
    ((conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp x hf).smul (covariant_smooth hf hA)))

private theorem apply_deriv {L : E → E →L[ℝ] ℂ} (hL : DifferentiableAt ℝ L x) (w : E) :
    HasFDerivAt (fun y => L y w) ((fderiv ℝ L x).flip w) x := by
  simpa using hL.hasFDerivAt.clm_apply (hasFDerivAt_const w x (𝕜 := ℝ))

theorem covariant_deriv (hf : ContDiffAt ℝ ∞ f x) (hA : ContDiffAt ℝ ∞ A x) (v w : E) :
    fderiv ℝ (covariant f A) x v w = fderiv ℝ (fderiv ℝ f) x v w +
      f x * fderiv ℝ A x v w + fderiv ℝ f x v * A x w := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he := (apply_deriv hd w).add ((hf.differentiableAt (by simp)).hasFDerivAt.mul
    (apply_deriv (hA.differentiableAt (by simp)) w))
  have eq := (apply_deriv ((covariant_smooth hf hA).differentiableAt (by simp)) w).unique he
  have h := DFunLike.congr_fun eq v
  rw [add_assoc,mul_comm (fderiv ℝ f x v)]
  exact h

theorem current_deriv (hh : ContDiffAt ℝ ∞ h x) (hf : ContDiffAt ℝ ∞ f x)
    (hA : ContDiffAt ℝ ∞ A x) (v w : E) :
    fderiv ℝ (current h f A) x v w =
      fderiv ℝ h x v * (conj (f x) * covariant f A x w).im +
      h x * (conj (f x) * fderiv ℝ (covariant f A) x v w +
        conj (fderiv ℝ f x v) * covariant f A x w).im := by
  have ha := apply_deriv ((covariant_smooth hf hA).differentiableAt (by simp)) w
  have hc := (conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
    (hf.differentiableAt (by simp)).hasFDerivAt).mul ha
  have hd := (hh.differentiableAt (by simp)).hasFDerivAt.mul
    (imCLM.hasFDerivAt.comp x hc)
  have hz := ((current_smooth hh hf hA).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const w x (𝕜 := ℝ))
  simp only [ContinuousLinearMap.comp_zero,zero_add] at hz
  have ht := DFunLike.congr_fun (hz.unique hd) v
  rw [add_comm,mul_comm (fderiv ℝ h x v),mul_comm (conj (fderiv ℝ f x v))]
  exact ht

private theorem alternating_algebra (t : ℝ) (z a b u v p q r : ℂ) :
    (2*t*a.re * (conj z * (v+z*b)).im +
        t * (conj z * (r+z*p+u*b) + conj u * (v+z*b)).im) -
    (2*t*b.re * (conj z * (u+z*a)).im +
        t * (conj z * (r+z*q+v*a) + conj v * (u+z*a)).im) =
      2*t * (conj (u+z*a) * (v+z*b)).im + t * ‖z‖ ^ 2 * (p-q).im := by
  simp [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem current_differential (hh : ContDiffAt ℝ ∞ h x) (hf : ContDiffAt ℝ ∞ f x)
    (hA : ContDiffAt ℝ ∞ A x) (hm : ∀ v, fderiv ℝ h x v = 2*h x*(A x v).re)
    (v w : E) :
    fderiv ℝ (current h f A) x v w - fderiv ℝ (current h f A) x w v =
      2 * h x * (conj (covariant f A x v) * covariant f A x w).im +
        h x * ‖f x‖ ^ 2 * (fderiv ℝ A x v w - fderiv ℝ A x w v).im := by
  have hsym := hf.isSymmSndFDerivAt (by simp)
  rw [current_deriv hh hf hA,current_deriv hh hf hA,hm,hm,covariant_deriv hf hA,
    covariant_deriv hf hA,hsym v w]
  exact alternating_algebra (h x) (f x) (A x v) (A x w) (fderiv ℝ f x v)
    (fderiv ℝ f x w) _ _ _

/-- The first derivative of the squared length is fixed by metric compatibility. -/
theorem norm_deriv (hh : DifferentiableAt ℝ h x) (hf : DifferentiableAt ℝ f x)
    (hm : ∀ v, fderiv ℝ h x v = 2*h x*(A x v).re) (v : E) :
    fderiv ℝ (fun y => h y * ‖f y‖ ^ 2) x v =
      2*h x*(conj (f x) * covariant f A x v).re := by
  have eq : (fun y => h y * ‖f y‖ ^ 2) =
      fun y => h y * (conj (f y) * f y).re := by
    funext y
    simp [Complex.sq_norm,Complex.normSq_apply]
  have hd := (conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hf.hasFDerivAt).mul
    hf.hasFDerivAt
  have he := hh.hasFDerivAt.mul (reCLM.hasFDerivAt.comp x hd)
  rw [eq]
  have ht := DFunLike.congr_fun he.fderiv v
  change fderiv ℝ (fun y => h y * (conj (f y) * f y).re) x v =
    h x * (conj (f x) * fderiv ℝ f x v + f x * conj (fderiv ℝ f x v)).re +
    (conj (f x) * f x).re * fderiv ℝ h x v at ht
  rw [ht,hm]
  change _ = 2*h x*(conj (f x) * (fderiv ℝ f x v + f x * A x v)).re
  simp
  ring

def plane : Coupling.TwoForm ℂ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (reCLM.smulRight (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ 0 imCLM))

theorem plane_apply (z w : ℂ) : plane ![z,w] = (conj z * w).im := by
  rw [plane, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  change ((-1 : ℤ)^0) • (z.re * w.im) + ((-1 : ℤ)^1) • (w.re * z.im) = _
  simp [mul_comm,add_comm]

theorem plane_comp (L : E →L[ℝ] ℂ) (v w : E) :
    plane.compContinuousLinearMap L ![v,w] = (conj (L v) * L w).im := by
  rw [← plane_apply]
  change plane (L ∘ ![v,w]) = _
  congr 1
  funext i
  fin_cases i <;> rfl

end NonlinearBKNMorphism.Bochner.Line
