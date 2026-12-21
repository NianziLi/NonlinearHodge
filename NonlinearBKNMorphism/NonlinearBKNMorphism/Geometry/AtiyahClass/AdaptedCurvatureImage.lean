import NonlinearBKNMorphism.Cohomology.Dolbeault.AdaptedResolution
import NonlinearBKNMorphism.Geometry.AtiyahClass.ImageCurvatureClass

/-! # Theorem 3.5 in adapted charts via the Dolbeault image sheaf -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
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
local instance : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) :=
  SheafComparison.standardHasExt X

local instance : ∀ x : X, FiniteDimensional ℂ (TangentSpace 𝓘(ℂ,B) (f x)) :=
  fun _ => (inferInstance : FiniteDimensional ℂ B)

/-- Locality and coordinate regularity for the chosen spaces of forms.
The degree-one local primitive of the curvature comes from its chart
formula. General local solvability and fine-sheaf acyclicity are unnecessary. -/
structure ImageAnalysis : Prop where
  localSmooth : AnalyticResolution.Local (X := TopCat.of X) P
  localOne : AnalyticResolution.Local (X := TopCat.of X) C.oneForms
  smoothMatrix : k.SmoothCoordinateMatrices (M := C.smoothHom) C.inverseHol
  precomp_smooth (O : Opens X) (a : Section C.smoothHom O)
      (q : k.holomorphicSequence.base.sections O) :
    (fun y : O => (a.val y).comp (q.val y)) ∈ C.smoothHom.regular O

def ImageAnalysis.inputs (h : C.ImageAnalysis) :
    AnalyticResolution.Inputs C.dbar k.holomorphicSequence :=
  Theorem35.resolutionInputs C.presentation k.holomorphicSequence k.regularPrecomposition
    h.localSmooth h.localOne

/-- Realize the already computed global Dolbeault class of curvature in
actual sheaf cohomology, with the tensor coefficients of the paper. -/
def curvatureClassViaImage (h : C.ImageAnalysis) (nabla : C.PureConnection) :=
  k.holomorphicSequence.toTensorH1
    (Theorem35.curvatureClassInSheaf C.presentation k.holomorphicSequence (h.inputs C)
      nabla.oneZero (C.slope nabla) (k.compatible_of_law C.dbar C.inverseHol C.coordinateLaw C.smoothCoefficients)
      (k.holomorphic_of_dbar C.inverseHol C.dbar C.coordinateLaw h.smoothMatrix))

/-- Theorem 3.5 of Li–Sheng on the actual holomorphic tangent sequence. -/
theorem theorem_3_5_image (h : C.ImageAnalysis) (nabla : C.PureConnection) :
    C.extensionClass = C.curvatureClassViaImage h nabla :=
  Theorem35.theorem_3_5_image_tensor C.presentation k.holomorphicSequence k.regularPrecomposition
    (h.inputs C) nabla.oneZero (C.slope nabla) (k.compatible_of_law C.dbar C.inverseHol C.coordinateLaw C.smoothCoefficients)
    (k.holomorphic_of_dbar C.inverseHol C.dbar C.coordinateLaw h.smoothMatrix)
    ⟨h.precomp_smooth, C.dbar_precomposition h.smoothMatrix⟩

/-- Any input for the full short Dolbeault resolution also gives the
regularity needed for the proof using its image. -/
def LocalAnalysis.imageAnalysis (h : C.LocalAnalysis) : C.ImageAnalysis :=
  ⟨h.localSmooth, h.localOne, h.smoothMatrix, h.precomp_smooth⟩

/-- Whenever the full local Dolbeault resolution is available, the two
realizations of the curvature class agree in the paper's sheaf H¹. -/
theorem curvatureClassViaImage_eq_curvatureSheafClass
    (h : C.LocalAnalysis) (nabla : C.PureConnection) :
    C.curvatureClassViaImage (h.imageAnalysis C) nabla =
      C.curvatureSheafClass (h.resolution C) nabla :=
  (C.theorem_3_5_image (h.imageAnalysis C) nabla).symm.trans (C.extension_eq_curvature h nabla)

end NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus
