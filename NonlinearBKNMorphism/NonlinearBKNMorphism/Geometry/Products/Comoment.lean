import NonlinearBKNMorphism.Geometry.Linearization.FlatSection
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Algebra.Lie.Prod

/-!
# Comoments on pullbacks and products

All calculations in this file are real. In a bundle chart the fiber
identification in the pullback is the identity. We treat a possibly
infinite dimensional normed space of Hamiltonians. Parallelism for a
varying test section is deduced from parallelism on constant sections.
-/
noncomputable section

namespace NonlinearBKNMorphism.Products

open VectorField
open Linearization.RealChart

variable {S B E F L M : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Hamiltonian equation at the fiber point. -/
def IsHamiltonian (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (h : E → ℝ) (X : E) (z : E) : Prop :=
  DifferentiableAt ℝ h z ∧ ∀ w, fderiv ℝ h z w = -ω X w

/-- Pullback by the chart map induced on a single fiber. -/
theorem pull_hamiltonian {ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {h : E → ℝ} {X : E} {y : F}
    {g : F → E} (hg : DifferentiableAt ℝ g y) (hh : IsHamiltonian ω h X (g y))
    (Y : F) (hy : fderiv ℝ g y Y = X) :
    IsHamiltonian (ω.compl₁₂ (fderiv ℝ g y).toLinearMap (fderiv ℝ g y).toLinearMap)
      (h ∘ g) Y y := by
  refine ⟨hh.1.comp _ hg, fun w => ?_⟩
  rw [fderiv_comp y hh.1 hg, ContinuousLinearMap.comp_apply, hh.2]
  change -ω X _ = -ω (fderiv ℝ g y Y) _
  rw [hy]
  rfl

section
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Sum of the two pullback forms, including the zero mixed blocks. -/
def sumForm (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (η : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) :
    E × F →ₗ[ℝ] E × F →ₗ[ℝ] ℝ :=
  ω.compl₁₂ (LinearMap.fst ℝ E F) (LinearMap.fst ℝ E F) +
    η.compl₁₂ (LinearMap.snd ℝ E F) (LinearMap.snd ℝ E F)

theorem sumForm_apply (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (η : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (u v : E × F) : sumForm ω η u v = ω u.1 v.1 + η u.2 v.2 := rfl

end

theorem product_hamiltonian {ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {η : F →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    {h : E → ℝ} {k : F → ℝ} {X e : E} {Y f : F}
    (hh : IsHamiltonian ω h X e) (hk : IsHamiltonian η k Y f) :
    IsHamiltonian (sumForm ω η) (fun z => h z.1 + k z.2) (X,Y) (e,f) := by
  have dh := (hh.1.hasFDerivAt.comp (f := Prod.fst) (e,f) hasFDerivAt_fst).fun_add
    (hk.1.hasFDerivAt.comp (f := Prod.snd) (e,f) hasFDerivAt_snd)
  simp only [Function.comp_apply] at dh
  refine ⟨dh.differentiableAt, fun w => ?_⟩
  rw [dh.fderiv, sumForm_apply]
  change fderiv ℝ h e w.1 + fderiv ℝ k f w.2 = -(ω X w.1 + η Y w.2)
  rw [hh.2, hk.2, neg_add]

/-- Pulling a closed form back by a C² map preserves closedness. -/
theorem pull_closed {g : F → E} {x : F} {ω : E → E [⋀^Fin 2]→L[ℝ] ℝ}
    (hg : ContDiffAt ℝ 2 g x) (hω : DifferentiableAt ℝ ω (g x))
    (hc : extDeriv ω (g x) = 0) :
    extDeriv (fun y => (ω (g y)).compContinuousLinearMap (fderiv ℝ g y)) x = 0 := by
  rw [extDeriv_pullback hω hg (by simp), hc]
  rfl

/-- The sum of two closed forms on the product chart. -/
theorem sum_closed {x : E} {ω η : E → E [⋀^Fin 2]→L[ℝ] ℝ}
    (hω : DifferentiableAt ℝ ω x) (hη : DifferentiableAt ℝ η x)
    (hc : extDeriv ω x = 0) (hd : extDeriv η x = 0) :
    extDeriv (ω + η) x = 0 := by
  rw [extDeriv_add hω hη, hc, hd, add_zero]

/-- In chart coordinates the total pullback map. -/
def overMap (π : S → B) (x : S × E) : B × E := (π x.1,x.2)

variable {π : S → B} {s : S} {e : E} {Γ : B × E → B →L[ℝ] E}

def realPull (π : S → B) (Γ : B × E → B →L[ℝ] E) (x : S × E) : S →L[ℝ] E :=
  (Γ (overMap π x)).comp (fderiv ℝ π x.1)

theorem overMap_derivative (hπ : DifferentiableAt ℝ π s) (e : E) (v : S) (w : E) :
    fderiv ℝ (overMap π) (s,e) (v,w) = (fderiv ℝ π s v,w) := by
  have h := (hπ.hasFDerivAt.comp (f := Prod.fst) (s,e) hasFDerivAt_fst).prodMk
    hasFDerivAt_snd
  exact DFunLike.congr_fun h.fderiv (v,w)

theorem pull_lift (hπ : DifferentiableAt ℝ π s) (e : E) (v : S) :
    fderiv ℝ (overMap π) (s,e) (v,realPull π Γ (s,e) v) =
      (fderiv ℝ π s v,Γ (π s,e) (fderiv ℝ π s v)) :=
  overMap_derivative hπ e v _

private theorem diff_realPull (hπ : ContDiffAt ℝ 2 π s)
    (hΓ : DifferentiableAt ℝ Γ (π s,e)) (u v : S) (w : E) :
    fderiv ℝ (lift (realPull π Γ) (fun _ => v)) (s,e) (u,w) =
      fderiv ℝ (lift Γ (fun _ => fderiv ℝ π s v)) (π s,e) (fderiv ℝ π s u,w) +
        Γ (π s,e) (fderiv ℝ (fderiv ℝ π) s u v) := by
  have hπ₁ := hπ.differentiableAt two_ne_zero
  have hπ₂ := (hπ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hO : DifferentiableAt ℝ (overMap π) (s,e) :=
    (hπ₁.comp (f := Prod.fst) (s,e) differentiableAt_fst).prodMk differentiableAt_snd
  have hV := (hπ₂.hasFDerivAt.comp (f := Prod.fst) (s,e) hasFDerivAt_fst).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) v (s,e))
  have hu := (hΓ.hasFDerivAt.comp (f := overMap π) (s,e) hO.hasFDerivAt).clm_apply hV
  have hc := hΓ.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (fderiv ℝ π s v) (π s,e))
  refine (DFunLike.congr_fun hu.fderiv (u,w)).trans ?_
  unfold lift
  rw [hc.fderiv]
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    overMap_derivative hπ₁, add_comm, show overMap π (s,e) = (π s,e) from rfl]

/-- Equation (pullback_real_curv), computed on constant base fields. -/
theorem pull_real_curvature (hπ : ContDiffAt ℝ 2 π s)
    (hΓ : DifferentiableAt ℝ Γ (π s,e)) (u v : S) :
    curvature (realPull π Γ) (fun _ => u) (fun _ => v) (s,e) =
      curvature Γ (fun _ => fderiv ℝ π s u) (fun _ => fderiv ℝ π s v) (π s,e) := by
  unfold curvature
  rw [diff_realPull hπ hΓ, diff_realPull hπ hΓ, (hπ.isSymmSndFDerivAt (by simp)).eq u v,
    add_sub_add_right_eq_sub]
  simp [lift, lieBracket, realPull, overMap]

/-- Pullback comoment, indexed by the underlying field on the original
fiber. In the identified chart the field is unchanged. -/
def comomentPull [AddCommGroup L] [Module ℝ L]
    (π : S → B) (μ : B × E → L →ₗ[ℝ] ℝ) (x : S × E) := μ (overMap π x)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup B] [NormedSpace ℝ B] in
theorem pull_equivariant [LieRing L] [Module ℝ L]
    {μ : B × E → L →ₗ[ℝ] ℝ} {ω : B × E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    {ξ : B × E → L → E} (h : ∀ x a b, μ x ⁅a,b⁆ = ω x (ξ x a) (ξ x b))
    (π : S → B) (x : S × E) (a b : L) :
    comomentPull π μ x ⁅a,b⁆ =
      (ω ∘ overMap π) x ((ξ ∘ overMap π) x a) ((ξ ∘ overMap π) x b) :=
  h _ _ _

/-- In minimal coupling the two evaluations upstairs and downstairs
agree. The element C represents the curvature field. Its value on the
fiber is computed using `pull_real_curvature`. -/
theorem pull_zeta [AddCommGroup L] [Module ℝ L]
    (μ : B × E → L →ₗ[ℝ] ℝ) (ω : B × E → (B × E) → (B × E) → ℝ)
    (ζ : B → B → B → ℝ) (C : B → B → B → L)
    (hπ : DifferentiableAt ℝ π s)
    (h : ∀ u v, ω (π s,e) (u,Γ (π s,e) u) (v,Γ (π s,e) v) =
      -μ (π s,e) (C (π s) u v) + ζ (π s) u v)
    (v w : S) :
    ω (π s,e) (fderiv ℝ (overMap π) (s,e) (v,realPull π Γ (s,e) v))
        (fderiv ℝ (overMap π) (s,e) (w,realPull π Γ (s,e) w)) =
      -comomentPull π μ (s,e) (C (π s) (fderiv ℝ π s v) (fderiv ℝ π s w)) +
        ζ (π s) (fderiv ℝ π s v) (fderiv ℝ π s w) := by
  rw [pull_lift hπ, pull_lift hπ]
  exact h _ _

end NonlinearBKNMorphism.Products
