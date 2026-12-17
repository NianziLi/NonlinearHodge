import ComplexFiberBundle.Geometry.AtiyahClass.AdaptedCurvatureImage
import ComplexFiberBundle.Geometry.AtiyahClass.BaseCurvatureClass

/-! # The mixed curvature obstruction over the base -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000

open scoped Manifold
open TopologicalSpace CategoryTheory

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus

open CoverDolbeault SplittingCochains

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  {k : Atlas (E := E) (B := B) f U V} (C : Calculus k)

local notation "P" => verticalForms (E := E) (B := B) (f := f) C.smoothHom
local instance directImageTotalHasExt : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) :=
  SheafComparison.standardHasExt X

local instance directImageFiniteTangent : ∀ x : X, FiniteDimensional ℂ (TangentSpace 𝓘(ℂ,B) (f x)) :=
  fun _ => (inferInstance : FiniteDimensional ℂ B)


variable {κ : Type u}

/-- The underlying continuous map of the fibration. -/
def underlyingFibrationMap : TopCat.of X ⟶ TopCat.of S :=
  TopCat.ofHom ⟨f, continuous_iff_continuousAt.mpr (fun x => (k.holomorphic x).continuousAt)⟩


variable (L : BaseObstruction.SaturatedSplittings (underlyingFibrationMap (k := k)) k.holomorphicSequence κ)
  (h : C.ImageAnalysis) (nabla : C.PureConnection)

local notation "compat" => (k.compatible_of_law C.dbar C.inverseHol C.coordinateLaw C.smoothCoefficients)
private abbrev curvSec : (h.inputs C).imageResolution.closed.sections ⊤ :=
  Theorem35.curvatureImageSection C.presentation k.holomorphicSequence (h.inputs C)
    nabla.oneZero (C.slope nabla) compat

private def comparisonRules : DolbeaultExtension.LocalRules (h.inputs C).imageResolution
    (fun x => (nabla.oneZero.lift x).val) (fun x => (nabla.oneZero.lift x).property)
    (fun x => (curvSec C h nabla).val ⟨x, trivial⟩) :=
  Theorem35.imageLocalRules C.presentation k.holomorphicSequence k.regularPrecomposition
    (h.inputs C) nabla.oneZero (C.slope nabla) compat
    ⟨h.precomp_smooth, C.dbar_precomposition h.smoothMatrix⟩

private theorem exactImageSequence : (h.inputs C).imageResolution.shortComplex.ShortExact :=
  (h.inputs C).imageShortExact (k.holomorphic_of_dbar C.inverseHol C.dbar C.coordinateLaw h.smoothMatrix)

local instance directImageBaseHasExt : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} S) :=
  SheafComparison.standardHasExt S

/-- The base class attached to a pure connection, with coefficients realized
as the direct image of the vertical-valued Hom sheaf. -/
def directImageCurvatureClass : Sheaf.H.{u+1}
    ((BaseObstruction.directImage (underlyingFibrationMap (k := k))).obj k.holomorphicSequence.coefficient.sheaf) 1 :=
  BaseObstruction.curvatureClass (underlyingFibrationMap (k := k)) k.holomorphicSequence (h.inputs C).imageResolution L
    k.regularPrecomposition.precomp (fun x => (nabla.oneZero.lift x).val)
    (fun x => (nabla.oneZero.lift x).property) (curvSec C h nabla) (comparisonRules C h nabla)
    (exactImageSequence C h)

theorem directImageCurvatureClass_zero_iff :
    C.directImageCurvatureClass L h nabla = 0 ↔ k.holomorphicSequence.HasGlobalSplitting :=
  BaseObstruction.curvatureClass_zero_iff (underlyingFibrationMap (k := k)) k.holomorphicSequence (h.inputs C).imageResolution L
    k.regularPrecomposition.precomp _ _ (curvSec C h nabla) (comparisonRules C h nabla) (exactImageSequence C h)

theorem directImageCurvatureClass_independent (m : C.PureConnection) :
    C.directImageCurvatureClass L h nabla = C.directImageCurvatureClass L h m := by
  let ob := BaseObstruction.obstruction (underlyingFibrationMap (k := k)) k.holomorphicSequence L k.regularPrecomposition.precomp
  have eqOb (n : C.PureConnection) : ob = C.directImageCurvatureClass L h n :=
    BaseObstruction.obstruction_eq_curvatureClass (underlyingFibrationMap (k := k)) k.holomorphicSequence (h.inputs C).imageResolution L
      k.regularPrecomposition.precomp _ _ _ (comparisonRules C h n) (exactImageSequence C h)
  exact (eqOb nabla).symm.trans (eqOb m)

/-- For a relatively holomorphic connection the global representative
on the inverse image of the full base open is the pulled-back mixed tensor. -/
theorem directImageCurvatureSection_mixed (rel : C.RelativelyHolomorphic nabla) :
    ((CategoryTheory.Limits.image.ι ((BaseObstruction.directImage (underlyingFibrationMap (k := k))).map
      (h.inputs C).imageResolution.dbar)).hom.app (Opposite.op ⊤)
      (BaseObstruction.curvatureSection (underlyingFibrationMap (k := k)) k.holomorphicSequence (h.inputs C).imageResolution L
        k.regularPrecomposition.precomp _ _ (curvSec C h nabla) (comparisonRules C h nabla))).val =
      (C.mixedRepresentative nabla rel).val.val := by
  erw [BaseObstruction.curvatureSection_spec, C.mixedRepresentative_eq_curvature]
  rfl

end NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus
