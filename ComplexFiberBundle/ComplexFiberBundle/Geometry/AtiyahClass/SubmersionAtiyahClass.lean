import ComplexFiberBundle.Geometry.AdaptedFrames.AtlasClassIndependence
import ComplexFiberBundle.Analysis.ComplexAnalysis.HolomorphicManifoldRegularity
import ComplexFiberBundle.Geometry.ComplexBundles.ExteriorCalculus

/-! # The Atiyah class of a finite-dimensional holomorphic submersion -/

noncomputable section
open CategoryTheory
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Submersion
open CoverDolbeault

universe u
variable {E B X S : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
  {f : X → S} (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x))

abbrev RelativeModel (E B : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B] := ULift.{u} (Fin (Module.finrank ℂ E - Module.finrank ℂ B)) → ℂ
local notation "V" => RelativeModel E B

def submersionCover : OpenCover X X := (holomorphic_submersion_standard_atlas hf surj).choose

def submersionAtlas : AdaptedFrames.Atlas (E := E) (B := B) f (submersionCover hf surj) V :=
  (holomorphic_submersion_standard_atlas hf surj).choose_spec.choose

theorem submersionAtlas_inverseHolomorphic : (submersionAtlas hf surj).InverseHolomorphic :=
  (holomorphic_submersion_standard_atlas hf surj).choose_spec.choose_spec

local instance : HasExt.{u+1} (SheafComparison.AbSheaf.{u,u} X) := SheafComparison.standardHasExt X
/-- The tangent-extension class A(X) constructed directly from holomorphicity
and surjectivity of the differential. Any other adapted atlas with the same
relative model gives the identical class under the coefficient identification. -/
def atiyahClass :=
  letI := NormedSpace.restrictScalars ℝ ℂ B
  (submersionAtlas hf surj).atlasAtiyahClass (submersionAtlas_inverseHolomorphic hf surj)

theorem atiyahClass_eq_any_atlas {ι : Type u} {W : OpenCover X ι}
    (l : AdaptedFrames.Atlas (E := E) (B := B) f W V) (hl : l.InverseHolomorphic) :
    letI := NormedSpace.restrictScalars ℝ ℂ B
    (submersionAtlas hf surj).transportTensorClass l (submersionAtlas_inverseHolomorphic hf surj) hl
      (atiyahClass hf surj) = l.atlasAtiyahClass hl := by
  letI := NormedSpace.restrictScalars ℝ ℂ B
  exact (submersionAtlas hf surj).atlasAtiyahClass_eq l (submersionAtlas_inverseHolomorphic hf surj) hl

/-- Theorem 3.5 for the Atiyah class of the holomorphic submersion itself.
The right side uses the closed curvature form of any smooth pure connection
in any chosen biholomorphic adapted atlas with the standard relative model,
the actual exterior Dolbeault differentials, and the identified coefficients. -/
theorem atiyahClass_eq_exteriorCurvature {ι : Type u} {W : OpenCover X ι}
    (l : AdaptedFrames.Atlas (E := E) (B := B) f W V) (hl : l.InverseHolomorphic) :
    letI := NormedSpace.restrictScalars ℝ ℂ B
    ∀ n : (l.exteriorCalculus hl).PureConnection,
      atiyahClass hf surj = l.transportTensorClass (submersionAtlas hf surj) hl
        (submersionAtlas_inverseHolomorphic hf surj)
        ((l.exteriorCalculus hl).curvatureClassViaImage
          (l.chartImageAnalysis (l.exteriorCalculus hl) rfl rfl) n) := by
  letI := NormedSpace.restrictScalars ℝ ℂ B
  intro n
  let K := submersionAtlas hf surj
  have hK := submersionAtlas_inverseHolomorphic hf surj
  calc
    atiyahClass hf surj = l.transportTensorClass K hl hK (l.atlasAtiyahClass hl) :=
      (l.atlasAtiyahClass_eq K hl hK).symm
    _ = _ := congrArg (l.transportTensorClass K hl hK)
      ((AdaptedFrames.Atlas.atlasAtiyahClass_eq_extensionClass (l.exteriorCalculus hl)).trans
        (l.theorem_3_5_smooth (l.exteriorCalculus hl) rfl rfl n))

end NonlinearHodge.PaperGeometry.Submersion
