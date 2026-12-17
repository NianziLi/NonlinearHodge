import ComplexFiberBundle.Geometry.Energy.SemisimpleSmoothEnergy

/-! # Pulling a closed two-form back along a local factorization

Smoothness and closedness along a fixed parametrization suffice for
every smooth reparametrization of it, even when the ambient two-form
has no prescribed regularity in transverse directions.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

open RelativeSymplectic

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2200000

attribute [local instance] Submersion.underlyingRealManifold

universe u
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IU" => 𝓘(ℝ,U)
local notation "IW" => 𝓘(ℝ,W)

/-- The two-form induced on the parameter space by the manifold differential. -/
def formAlong (Ω : D.total.carrier → Form D.total.model) (f : U → D.total.carrier)
    (t : U) : Form U :=
  let d := mfderiv IU IX f t
  (Ω (f t)).bilinearComp d d

/-- A local factorization through a smooth parametrization with closed
pullback gives a smooth closed pullback on the source. -/
theorem formAlong_closed_of_factor {Ω : D.total.carrier → Form D.total.model}
    {f : U → D.total.carrier} {t : U} {σ : W → D.total.carrier} {g : U → W}
    (hf : f =ᶠ[𝓝 t] σ ∘ g) (hg : ContDiffAt ℝ ∞ g t)
    (hσ : ContMDiffAt IW IX ∞ σ (g t))
    (hΩ : ContDiffAt ℝ ∞ (formAlong (D := D) Ω σ) (g t) ∧
      ∀ a b c, exterior (formAlong (D := D) Ω σ) (g t) a b c = 0)
    (skew : ∀ u v, formAlong (D := D) Ω σ (g t) u v = -formAlong (D := D) Ω σ (g t) v u) :
    ContDiffAt ℝ ∞ (formAlong (D := D) Ω f) t ∧
      ∀ a b c, exterior (formAlong (D := D) Ω f) t a b c = 0 := by
  have eq : formAlong (D := D) Ω f =ᶠ[𝓝 t] fun y =>
      (formAlong (D := D) Ω σ (g y)).bilinearComp (fderiv ℝ g y) (fderiv ℝ g y) := by
    have near := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp
      (hσ.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp))
    have hg' := (hg.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).eventually (by simp)
    filter_upwards [hf.eventuallyEq_nhds, hg', hg.continuousAt.eventually near] with y hy dy ds
    have d : (mfderiv IU IX f y : U →L[ℝ] D.total.model) =
        (mfderiv IW IX σ (g y)).comp (fderiv ℝ g y) := by
      rw [hy.mfderiv_eq, mfderiv_comp y (ds.mdifferentiableAt (by simp))
        (dy.differentiableAt one_ne_zero).mdifferentiableAt, mfderiv_eq_fderiv]
      rfl
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    change Ω (f y) (mfderiv IU IX f y a) (mfderiv IU IX f y b) = _
    rw [d, hy.self_of_nhds]
    rfl
  refine ⟨(pullback_smooth hg hΩ.1).congr_of_eventuallyEq eq, ?_⟩
  intro a b c
  rw [exterior_congr eq, exterior_pullback (hg.of_le (WithTop.coe_le_coe.mpr le_top))
    (hΩ.1.differentiableAt (by simp)) skew]
  exact hΩ.2 _ _ _

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
