import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Hessian at a fixed point of a Hamiltonian flow

In a linearizing chart the kernel of the infinitesimal action is
the critical plane. The Hessian is positive transverse to this plane
unless there is a complex line of negative directions.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open Filter Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem positive_off_kernel (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ u v, B u v = B v u) (hp : ∀ u, 0 ≤ B u u) (v : E) (hne : B v ≠ 0) :
    0 < B v v := by
  by_contra! h
  have he : B v v = 0 := le_antisymm h (hp _)
  let q := fun w => B w w
  have hm : IsLocalMin q v := Eventually.of_forall fun w =>
    show B v v ≤ B w w from he ▸ hp w
  have hd := B.hasFDerivAt (x := v) |>.clm_apply (hasFDerivAt_id v)
  have hz := hm.fderiv_eq_zero
  have e := hd.fderiv.symm.trans hz
  apply hne
  ext w
  have hw := DFunLike.congr_fun e w
  simp only [add_apply,ContinuousLinearMap.flip_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,zero_apply,id_eq,hs w v] at hw
  change B v w = 0
  linarith

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- The local moment equation in a complex chart linearizing the flow.
The sign of the moment is absorbed in the alternating form. -/
structure LinearMoment (f : E → ℝ) (A : E →L[ℂ] E)
    (Ω : E → E →L[ℝ] E →L[ℝ] ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 f 0
  regular : DifferentiableAt ℝ Ω 0
  equation : ∀ᶠ x in 𝓝 0, fderiv ℝ f x = Ω x (A x)
  nondegenerate : ∀ v, Ω 0 v = 0 → v = 0
  invariant : ∀ u v, Ω 0 (Complex.I • u) (Complex.I • v) = Ω 0 u v

namespace LinearMoment

variable {f : E → ℝ} {A : E →L[ℂ] E} {Ω : E → E →L[ℝ] E →L[ℝ] ℝ}
    (h : LinearMoment f A Ω)
include h

theorem hessian (u : E) : fderiv ℝ (fderiv ℝ f) 0 u = Ω 0 (A u) := by
  have hd := h.regular.hasFDerivAt.clm_apply ((A.restrictScalars ℝ).hasFDerivAt)
  rw [show fderiv ℝ (fderiv ℝ f) 0 = _ from
    (hd.congr_of_eventuallyEq h.equation).fderiv]
  simp

omit [IsScalarTower ℝ ℂ E] in
theorem critical_of_kernel : ∀ᶠ x in 𝓝 0, A x = 0 → fderiv ℝ f x = 0 := by
  filter_upwards [h.equation] with x hx hz
  rw [hx,hz,map_zero]

omit [IsScalarTower ℝ ℂ E] in
theorem critical : fderiv ℝ f 0 = 0 := h.critical_of_kernel.self_of_nhds (map_zero _)

theorem scale_hessian (z : ℂ) (u : E) :
    fderiv ℝ (fderiv ℝ f) 0 (z • u) (z • u) = ‖z‖ ^ 2 * fderiv ℝ (fderiv ℝ f) 0 u u := by
  let B := fderiv ℝ (fderiv ℝ f) 0
  have hj : B (Complex.I • u) (Complex.I • u) = B u u := by
    unfold B
    rw [h.hessian,h.hessian,map_smul A,h.invariant]
  have hv : B (Complex.I • u) u = - B u (Complex.I • u) := by
    have he : B (Complex.I • u) (Complex.I • (Complex.I • u)) = B u (Complex.I • u) := by
      unfold B
      rw [h.hessian,h.hessian,map_smul A,h.invariant]
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg] at he
    linarith
  have hz : z • u = z.re • u + z.im • (Complex.I • u) := by
    have hc (x : ℝ) (v : E) : (x : ℂ) • v = x • v := by
      simpa using (smul_assoc x (1 : ℂ) v)
    rw [← hc,← hc,smul_smul,← add_smul,Complex.re_add_im]
  change B _ _ = _ * B _ _
  rw [hz,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hj,hv]
  ring

theorem alternative :
    (∀ u, A u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) 0 u u) ∨
    ∃ u, ∀ z : ℂ, z ≠ 0 → fderiv ℝ (fderiv ℝ f) 0 (z • u) (z • u) < 0 := by
  by_cases hp : ∀ u, 0 ≤ fderiv ℝ (fderiv ℝ f) 0 u u
  · left
    intro u hu
    apply positive_off_kernel _ (h.smooth.isSymmSndFDerivAt (by simp)).eq hp
    rw [h.hessian]
    exact fun e => hu (h.nondegenerate _ e)
  · push Not at hp
    obtain ⟨u,hu⟩ := hp
    exact Or.inr ⟨u,fun z hz => by
      rw [h.scale_hessian]
      exact mul_neg_of_pos_of_neg (pow_pos (norm_pos_iff.mpr hz) _) hu⟩

end LinearMoment
end NonlinearBKNMorphism.ProjectiveMonodromy
