import NonlinearBKNMorphism.Cohomology.Sections.ExactForms

/-!
# The exact Jacobian two-form of a complex-valued function

On the real plane underlying the complex numbers the area form has
primitive x dy. Pullback gives a global primitive of the Jacobian
without compactness or a choice of complex coordinates on the source.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Scalar

open Bochner Coupling.Global
open scoped Manifold ContDiff ComplexConjugate

private def planePrimitive : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  Complex.reCLM.smulRight Complex.imCLM

private def planeArea : Subfibrations.TwoForm ℂ ℂ :=
  fun z => extDeriv (asOne ∘ planePrimitive) z

private theorem planeArea_apply (z u v : ℂ) :
    val planeArea z ![u,v] = (conj u * v).im := by
  change extDeriv (asOne ∘ planePrimitive) z ![u,v] = _
  rw [extDeriv_asOne planePrimitive.differentiableAt, planePrimitive.fderiv]
  change u.re * v.im - v.re * u.im = _
  rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem planeArea_exact : ExactTwo planeArea := by
  refine ⟨planePrimitive, ?_⟩
  intro n p U ho hp
  have smooth (x : Fin n → ℝ) (hx : x ∈ U) : ContDiffAt ℝ ∞ p x :=
    contMDiffAt_iff_contDiffAt.mp (hp.contMDiffAt (ho.mem_nhds hx))
  have he : plotOne planePrimitive p = fun x =>
      (planePrimitive (p x)).comp (fderiv ℝ p x) := by
    funext x
    rw [plotOne,D,mfderiv_eq_fderiv]
    rfl
  constructor
  · rw [he]
    intro x hx
    exact ((planePrimitive.contDiff.contDiffAt.comp x (smooth x hx)).clm_comp
      ((smooth x hx).fderiv_right (m := ∞) (by simp))).contDiffWithinAt
  · intro x hx
    let L := (asOne (C := ℂ)).toContinuousLinearEquiv.toContinuousLinearMap
    have h : DifferentiableAt ℝ (asOne ∘ planePrimitive) (p x) :=
      L.differentiableAt.comp (p x) planePrimitive.differentiableAt
    rw [he,plot,D,mfderiv_eq_fderiv]
    exact extDeriv_pullback h (smooth x hx) (by simp)

variable (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    {S : Type*} [TopologicalSpace S] [ChartedSpace B S] (f : S → ℂ)

/-- Pullback of the real area form by a complex-valued function. -/
def jacobian : Subfibrations.TwoForm B S := Subfibrations.pullTwo B f planeArea

theorem jacobian_apply (s : S) (u v : B) :
    val (jacobian B f) s ![u,v] =
      (conj (D B ℂ f s u) * D B ℂ f s v).im := by
  rw [jacobian, val_pull, planeArea_apply]

theorem jacobian_exact (hf : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,ℂ) ∞ f) :
    ExactTwo (jacobian B f) :=
  planeArea_exact.pull hf

end NonlinearBKNMorphism.Vanishing.Scalar
