import NonlinearBKNMorphism.Geometry.Correspondence.CriticalHessian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Pullback of the moment equation to a linearizing chart

The differential of the inverse chart transports both arguments of the
form. The equation is local around the fixed point, while nondegeneracy
and invariance under the complex structure are needed only at that point.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The form in the linearizing coordinates. -/
def pullMomentForm (e : OpenPartialHomeomorph E E) (Ω : E → E →L[ℝ] E →L[ℝ] ℝ)
    (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (Ω (e.symm x)).bilinearComp (fderiv ℝ e.symm x) (fderiv ℝ e.symm x)

theorem pullMomentForm_apply (e : OpenPartialHomeomorph E E)
    (Ω : E → E →L[ℝ] E →L[ℝ] ℝ) (x u v : E) :
    pullMomentForm e Ω x u v = Ω (e.symm x) (fderiv ℝ e.symm x u) (fderiv ℝ e.symm x v) :=
  rfl

private theorem compLinear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] V) {f : E → V} (hf : DifferentiableAt ℝ f 0) :
    DifferentiableAt ℝ (L ∘ f) 0 :=
  L.differentiableAt.comp (0 : E) hf

private theorem pullMomentForm_diff {e : OpenPartialHomeomorph E E}
    {Ω : E → E →L[ℝ] E →L[ℝ] ℝ} (hΩ : DifferentiableAt ℝ Ω (e.symm 0))
    (hi : ContDiffAt ℝ 2 e.symm 0) :
    DifferentiableAt ℝ (pullMomentForm e Ω) 0 := by
  have hd := (hi.fderiv_right (m := 1) (le_refl 2)).differentiableAt_one
  have hc := (hΩ.comp 0 (hi.differentiableAt (by simp))).clm_comp hd
  let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  exact compLinear L ((compLinear L hc).clm_comp hd)

private theorem inverse_differentials {e : OpenPartialHomeomorph E E} {x : E}
    (hx : x ∈ e.source) (he : DifferentiableAt ℝ e x) (hi : DifferentiableAt ℝ e.symm (e x))
    (v : E) : fderiv ℝ e.symm (e x) (fderiv ℝ e x v) = v := by
  have h : e.symm ∘ e =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy using e.left_inv hy
  have hd := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x hi he, fderiv_id] at hd
  exact DFunLike.congr_fun hd v

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {p : E} {f : E → ℝ} {Ω : E → E →L[ℝ] E →L[ℝ] ℝ} {X : E → E}
    {e : OpenPartialHomeomorph E E} {A : E →L[ℂ] E}
    (hf : ContDiffAt ℝ 2 f p) (hΩ : DifferentiableAt ℝ Ω p)
    (heq : ∀ᶠ x in 𝓝 p, fderiv ℝ f x = Ω x (X x))
    (hnd : ∀ v, Ω p v = 0 → v = 0)
    (hJ : ∀ u v, Ω p (Complex.I • u) (Complex.I • v) = Ω p u v)
    (hp : p ∈ e.source) (h0 : e p = 0)
    (he : ContDiffAt ℂ 2 e p) (hi : ContDiffAt ℂ 2 e.symm 0)
    (hX : ∀ᶠ x in 𝓝 p, fderiv ℂ e x (X x) = A (e x))

include hf hΩ heq hnd hJ hp h0 he hi hX

/-- The original local Hamiltonian equation gives the linear moment
equation for the actual pullback form. -/
theorem pull_moment_form : LinearMoment (f ∘ e.symm) A (pullMomentForm e Ω) := by
  have ht : (0 : E) ∈ e.target := h0 ▸ e.map_source hp
  have hi0 : e.symm 0 = p := by rw [← h0, e.left_inv hp]
  have hir : ContDiffAt ℝ 2 e.symm 0 := hi.restrict_scalars ℝ
  have her : ContDiffAt ℝ 2 e p := he.restrict_scalars ℝ
  have hi' := hir.differentiableAt (by simp)
  have he' := her.differentiableAt (by simp)
  refine ⟨ContDiffAt.comp 0 (by rwa [hi0]) hir, pullMomentForm_diff (by rwa [hi0]) hir,
    ?_, ?_, ?_⟩
  · have htend : Tendsto e.symm (𝓝 0) (𝓝 p) := hi0 ▸ hi.continuousAt.tendsto
    filter_upwards [e.open_target.mem_nhds ht, htend.eventually heq, htend.eventually hX,
        htend.eventually (hf.eventually (by simp)), htend.eventually (he.eventually (by simp)),
        hir.eventually (by simp)] with x hx hfx hXx hf' hec hic
    have hde := hec.differentiableAt (by simp)
    have hdi := hic.differentiableAt (by simp)
    have hd := inverse_differentials (e.map_target hx) (hde.restrictScalars ℝ)
      (by rw [e.right_inv hx]; exact hdi) (X (e.symm x))
    have hder : fderiv ℝ e (e.symm x) (X (e.symm x)) = A x := by
      rw [hde.fderiv_restrictScalars ℝ]
      exact hXx.trans (congrArg A (e.right_inv hx))
    rw [e.right_inv hx, hder] at hd
    rw [fderiv_comp x (hf'.differentiableAt (by simp)) hdi, hfx]
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.comp_apply, pullMomentForm_apply, hd]
  · intro v hv
    have hl (w : E) : fderiv ℝ e.symm 0 (fderiv ℝ e p w) = w := by
      have h := inverse_differentials hp he' (by rwa [h0]) w
      rwa [h0] at h
    have hr := inverse_differentials (e := e.symm) ht hi' (by
      change DifferentiableAt ℝ e _
      rwa [hi0]) v
    have hz : fderiv ℝ e.symm 0 v = 0 := by
      apply hnd
      apply ContinuousLinearMap.ext
      intro w
      have h := DFunLike.congr_fun hv (fderiv ℝ e p w)
      rw [pullMomentForm_apply, hi0, hl, zero_apply] at h
      exact h
    rw [hz, map_zero] at hr
    exact hr.symm
  · intro u v
    have hm (w : E) : fderiv ℝ e.symm 0 (Complex.I • w) =
        Complex.I • fderiv ℝ e.symm 0 w := by
      rw [(hi.differentiableAt (by simp)).fderiv_restrictScalars ℝ]
      exact map_smul (fderiv ℂ e.symm 0) Complex.I w
    rw [pullMomentForm_apply, pullMomentForm_apply, hi0, hm, hm, hJ]

theorem pull_moment_plane : ∃ Ω', LinearMoment (f ∘ e.symm) A Ω' :=
  ⟨_, pull_moment_form hf hΩ heq hnd hJ hp h0 he hi hX⟩

end NonlinearBKNMorphism.ProjectiveMonodromy
