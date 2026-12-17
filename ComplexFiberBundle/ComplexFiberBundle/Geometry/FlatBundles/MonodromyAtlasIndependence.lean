import ComplexFiberBundle.Geometry.ParallelTransport.CompleteFromHorizontalProducts

/-! # Monodromy comparison for two atlases of the same connection -/

noncomputable section
open CategoryTheory
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts.HorizontalProducts

universe u
variable {X B Y Y' : ComplexManifold.{u}} {f : X.carrier → B.carrier}
  {ι κ : Type u}
  {s : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x}
  (A : HorizontalProducts X B Y f s ι) (D : HorizontalProducts X B Y' f s κ)

private theorem identity_preserves (x : X.carrier) (v : B.model) :
    mfderiv 𝓘(ℂ,X.model) 𝓘(ℂ,X.model) (𝟙 X : X ⟶ X).toFun x ((s x).val v) = (s x).val v := by
  change mfderiv 𝓘(ℂ,X.model) 𝓘(ℂ,X.model) id x _ = _
  rw [mfderiv_id]
  rfl

/-- The identity of the original total space gives an isomorphism between
the geometric core atlases of the same tangent splitting. -/
def atlasIsoOfSameSplitting : A.atlasBundle ≅ D.atlasBundle where
  hom := A.atlasMorphismOfDerivative D (𝟙 X) (fun _ => rfl) identity_preserves
  inv := D.atlasMorphismOfDerivative A (𝟙 X) (fun _ => rfl) identity_preserves
  hom_inv_id := by
    apply AtlasBundle.Hom.ext
    intro z
    change A.originalEquiv.symm (D.originalEquiv (D.originalEquiv.symm (A.originalEquiv z))) = z
    rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  inv_hom_id := by
    apply AtlasBundle.Hom.ext
    intro z
    change D.originalEquiv.symm (A.originalEquiv (A.originalEquiv.symm (D.originalEquiv z))) = z
    rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]

/-- The calculation of monodromy is independent of the choice of auxiliary
horizontal product charts for a fixed differential connection. -/
def transportIsoOfSameSplitting :
    A.atlasBundle.transport ≅ D.atlasBundle.transport :=
  AtlasBundle.monodromyFunctor.mapIso (atlasIsoOfSameSplitting A D)

end NonlinearHodge.PaperGeometry.FlatCharts.HorizontalProducts
