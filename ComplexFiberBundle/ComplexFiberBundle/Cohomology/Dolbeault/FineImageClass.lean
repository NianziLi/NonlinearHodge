import ComplexFiberBundle.Cohomology.Sheaves.FineVerticalHom
import ComplexFiberBundle.Cohomology.Dolbeault.CanonicalImageClass

/-! # The signed comparison on the whole canonical local-image complex -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 140000
open TopologicalSpace CategoryTheory
open scoped Manifold NonlinearHodge.PaperGeometry.Theorem35

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault SplittingCochains

universe u
variable {X S E B V ι : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X] [T2Space X] [SigmaCompactSpace X]
  [TopologicalSpace S] [ChartedSpace B S] {f : X → S} {U : OpenCover X ι}
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ V] (k : Atlas (E := E) (B := B) f U V)

local instance fineImageClassHasExt : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) :=
  SheafComparison.standardHasExt X

/-- The quotient of globally locally exact coefficient-valued forms by global
derivatives maps bijectively to the holomorphic coefficient sheaf's first
cohomology. This uses the real partitions of unity constructed for the smooth
vertical Hom sheaf. -/
theorem canonicalSignedImageClass_bijective_of_manifold (hinv : k.InverseHolomorphic) :
    Function.Bijective (k.canonicalSignedImageClass hinv) :=
  k.canonicalSignedImageClass_bijective hinv (k.smoothVerticalH1_vanishes hinv)

/-- The signed Dolbeault comparison as an equivalence of the underlying types. -/
def canonicalImageEquiv (hinv : k.InverseHolomorphic) :
    GlobalDolbeault.H1 (k.imageDbarData hinv) ≃ Sheaf.H.{u+1} k.holomorphicSequence.coefficient.sheaf 1 :=
  Equiv.ofBijective _ (k.canonicalSignedImageClass_bijective_of_manifold hinv)

/-- Equivalence with the tensor coefficient group used in the statement of Theorem 3.5. -/
def canonicalImageTensorEquiv (hinv : k.InverseHolomorphic) :
    GlobalDolbeault.H1 (k.imageDbarData hinv) ≃
      Sheaf.H.{u+1} k.holomorphicSequence.tensorCoefficient.sheaf 1 :=
  k.canonicalSignedImageTensorEquiv hinv (k.smoothVerticalH1_vanishes hinv)

/-- Under this equivalence the curvature of every pure connection represents
the extension class of the holomorphic tangent sequence. -/
theorem theorem_3_5_image_equiv (hinv : k.InverseHolomorphic)
    (nabla : (k.imageCalculus hinv).PureConnection) :
    (k.imageCalculus hinv).extensionClass =
      k.canonicalImageTensorEquiv hinv
        (GlobalDolbeault.classOf (k.imageDbarData hinv) ((k.imageCalculus hinv).curvature nabla)) :=
  k.theorem_3_5_signed_image hinv nabla

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
