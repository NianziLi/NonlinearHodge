import NonlinearBKNMorphism.Geometry.Correspondence.SpanEmbedding

/-!
# Restricting projective transformations to the span of the image

A transformation taking every representative to a multiple of another
representative preserves their span. In finite dimension the restricted
operator is invertible by injectivity alone.
-/

noncomputable section
open NonlinearHodge.PaperGeometry

namespace NonlinearBKNMorphism.ProjectiveMonodromy.Coordinates

universe u
variable {I : Type} [Fintype I] {Y : ComplexManifold.{u}}
    (H : Submodule ℂ (I → ℂ))

/-- A linear coordinate projection extending the inverse of the inclusion. -/
def projection : (I → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ H) → ℂ) :=
  (inclusion H).leftInverse

theorem projection_inclusion (v : Fin (Module.finrank ℂ H) → ℂ) :
    projection H (inclusion H v) = v :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (inclusion_injective H)) v

theorem inclusion_projection {v : I → ℂ} (hv : v ∈ H) :
    inclusion H (projection H v) = v :=
  inclusion_leftInverse H hv

variable (d : Coordinates Y I) (R : (I → ℂ) ≃ₗ[ℂ] (I → ℂ))
    (hr : ∀ y, ∃ z, ∃ a : ℂ, R (d.lift y).ofLp = a • (d.lift z).ofLp)

local notation "E" => (Fin (Module.finrank ℂ d.liftSpan) → ℂ)

private def restrictedLin : E →ₗ[ℂ] E :=
  (projection d.liftSpan).comp (R.toLinearMap.comp (inclusion d.liftSpan))

include hr in
theorem maps_liftSpan {v : I → ℂ} (hv : v ∈ d.liftSpan) : R v ∈ d.liftSpan := by
  have h : d.liftSpan ≤ d.liftSpan.comap R.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    change R (d.lift y).ofLp ∈ d.liftSpan
    obtain ⟨z, a, he⟩ := hr y
    rw [he]
    exact d.liftSpan.smul_mem a (d.mem_liftSpan z)
  exact h hv

include hr in
private theorem inclusion_restrictedLin (v : E) :
    inclusion d.liftSpan (d.restrictedLin R v) = R (inclusion d.liftSpan v) :=
  inclusion_projection _ (d.maps_liftSpan R hr (inclusion_mem d.liftSpan v))

/-- The automorphism on the smaller homogeneous coordinate space. -/
def restrictMatrix : E ≃ₗ[ℂ] E := by
  have hi : Function.Injective (d.restrictedLin R) := by
    intro v w h
    apply inclusion_injective d.liftSpan
    apply R.injective
    rw [← d.inclusion_restrictedLin R hr, ← d.inclusion_restrictedLin R hr, h]
  exact LinearEquiv.ofBijective (d.restrictedLin R) ⟨hi, LinearMap.surjective_of_injective hi⟩

theorem inclusion_restrictMatrix (v : E) :
    inclusion d.liftSpan (d.restrictMatrix R hr v) = R (inclusion d.liftSpan v) :=
  d.inclusion_restrictedLin R hr v

theorem inclusion_restrictMatrix_symm (v : E) :
    inclusion d.liftSpan ((d.restrictMatrix R hr).symm v) = R.symm (inclusion d.liftSpan v) := by
  apply R.injective
  rw [← d.inclusion_restrictMatrix R hr, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem restrictMatrix_apply (v : E) :
    d.restrictMatrix R hr v = projection d.liftSpan (R (inclusion d.liftSpan v)) := rfl

theorem restrictMatrix_symm_apply (v : E) :
    (d.restrictMatrix R hr).symm v = projection d.liftSpan (R.symm (inclusion d.liftSpan v)) := by
  rw [← d.inclusion_restrictMatrix_symm R hr, projection_inclusion]

end NonlinearBKNMorphism.ProjectiveMonodromy.Coordinates
