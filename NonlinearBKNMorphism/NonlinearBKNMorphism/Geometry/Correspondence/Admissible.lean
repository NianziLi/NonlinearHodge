import NonlinearBKNMorphism.Geometry.FlatBundles.MonodromyAssociatedBundle

/-!
# Admissible and flat morphisms in Theorem 1.13

We use the suspension model of the first paper. ProjectiveFiber includes
the comparison between the algebraic and complex analytic realizations
of the action. Obtaining this comparison from Hamiltonianity alone is a
separate input to the application.
-/

noncomputable section
namespace NonlinearBKNMorphism.Admissible

open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles.JointAuxiliary

universe u

variable {S : KahlerBase.{u}} {X Y : ReductiveOfKahlerType S}

abbrev Hom (X Y : ReductiveOfKahlerType S) := {F : FlatMorphism X Y // IsAdmissible F}

/-- Forgetting admissibility is injective. -/
def inclusion : Hom X Y ↪ FlatMorphism X Y := ⟨Subtype.val, Subtype.val_injective⟩

/-- The admissibility test can be performed on the paired closure. -/
theorem range_inclusion :
    Set.range (inclusion (X := X) (Y := Y)) = {F | JointEquivariant F} := by
  ext F
  constructor
  · rintro ⟨⟨G, hG⟩, rfl⟩
    exact joint_equivariant hG
  · intro h
    exact ⟨⟨F, admissible h⟩, rfl⟩

/-- Every projective flat morphism is admissible for the given algebraic
presentations. The two maps on suspensions agree on all representatives. -/
def projectiveEquiv (M : AlgebraicFiber X) (N : AlgebraicFiber Y)
    (p : ProjectiveFiber M) (q : ProjectiveFiber N) : Hom X Y ≃ FlatMorphism X Y where
  toFun := inclusion
  invFun F := ⟨F, admissible_of_projective M N p q F⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem projective_onTotal (M : AlgebraicFiber X) (N : AlgebraicFiber Y)
    (p : ProjectiveFiber M) (q : ProjectiveFiber N) (F : FlatMorphism X Y) (s : S.Cover)
    (y : X.Y.carrier) :
    ((projectiveEquiv M N p q).symm F).val.onTotal (X.bracket s y) =
      Y.bracket s (F.ψ y) := F.onTotal_bracket _ _

end NonlinearBKNMorphism.Admissible
