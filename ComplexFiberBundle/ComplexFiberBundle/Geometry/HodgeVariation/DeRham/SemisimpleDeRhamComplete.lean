import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleDeRhamBundle
import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleDeRhamDbar

/-! # Completeness on the original Dolbeault manifold

Pull a horizontal path in the given de Rham bundle back by the smooth
comparison. The derivative is taken within the closed time interval,
so the lifting equation also holds at both endpoints.
-/

noncomputable section

open scoped Manifold ContDiff

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

open FlatCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 1800000

universe u v w

attribute [local instance] Submersion.underlyingRealManifold

variable {S X Y : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {ι : Type w} {κ : Type u} {a : VariationAtlas.{u,v,w} D ι}
  {π : X.carrier → S.carrier}
  {τ : ∀ z, TangentSequence.HorizontalLift (E := X.model) (B := S.model) π z}
  {A : HorizontalProducts X S Y π τ κ}

local notation "ID" => 𝓘(ℝ,D.total.model)
local notation "IX" => 𝓘(ℝ,X.model)
local notation "IS" => 𝓘(ℝ,S.model)
local notation "IR" => 𝓘(ℝ,ℝ)

namespace VariationAtlas

variable (a : VariationAtlas.{u,v,w} D ι)

/-- The time-dependent velocity field on the original real total space. -/
def gmVelocity (γ : ℝ → S.carrier) (t : ℝ) (x : D.total.carrier) :
    ℝ →L[ℝ] D.total.model :=
  let L : S.model →ₗ[ℝ] D.total.model := (a.descend x).gm.val
  L.toContinuousLinearMap.comp (mfderiv IR IS γ t)

theorem gmVelocity_apply (γ : ℝ → S.carrier) (t : ℝ) (x : D.total.carrier) (v : ℝ) :
    a.gmVelocity γ t x v = (a.descend x).gm.val (mfderiv IR IS γ t v) := rfl

end VariationAtlas

namespace DeRhamComparison

variable (G : DeRhamComparison a A) (h : a.SmoothPatches)

/-- The inverse comparison sends de Rham horizontal vectors to the
reconstructed lift in the native Dolbeault tangent spaces. -/
theorem inverse_gm (z : X.carrier) (μ : S.model) :
    mfderiv IX ID (G.smoothComparison h).symm z ((τ z).val μ) =
      (a.descend ((G.smoothComparison h).symm z)).gm.val μ := by
  have onto : Function.Surjective (G.smoothComparison h) := (G.smoothComparison h).surjective
  obtain ⟨x,rfl⟩ := onto z
  rw [(G.smoothComparison h).symm_apply_apply, ← G.pullLift_eq h x]
  exact (G.tangentEquiv_symm_apply h x ((τ (G.comparison x)).val μ)).symm

include G h in
/-- Every smooth base path admits a horizontal lift through each initial
point, using the original real manifold and the reconstructed splitting. -/
theorem gm_complete (γ : ℝ → S.carrier)
    (smooth : ∀ t ∈ unitInterval, ContMDiffAt IR IS ∞ γ t)
    (x : D.total.carrier) (hx : D.projection x = γ 0) :
    ProperHorizontalLift.LiftTo (I := ID) D.projection γ (a.gmVelocity γ) 0 1 x := by
  let e := G.smoothComparison h
  obtain ⟨c,hc,lift⟩ := A.smoothComplete γ smooth (e x) ((G.smoothComparison_over h x).trans hx)
  refine ⟨e.symm ∘ c, ?_, ?_⟩
  · rw [Function.comp_apply, hc, e.symm_apply_apply]
  intro t ht
  obtain ⟨proj,deriv⟩ := lift t ht
  constructor
  · exact (G.smoothComparison_over h (e.symm (c t))).symm.trans
      ((congrArg π (e.apply_symm_apply (c t))).trans proj)
  · have d : HasMFDerivAt IX ID e.symm (c t) (mfderiv IX ID e.symm (c t)) :=
      (e.symm.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
    apply (d.comp_hasMFDerivWithinAt t deriv).congr_mfderiv
    exact ContinuousLinearMap.ext fun v => G.inverse_gm h (c t) (mfderiv IR IS γ t v)

end DeRhamComparison

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
