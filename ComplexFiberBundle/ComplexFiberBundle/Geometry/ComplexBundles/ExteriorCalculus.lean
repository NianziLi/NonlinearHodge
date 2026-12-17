import ComplexFiberBundle.Geometry.AdaptedFrames.AtlasExteriorLaws
import ComplexFiberBundle.Geometry.ComplexBundles.SmoothTwoFormModel

/-! # The geometric Dolbeault calculus in degrees zero, one and two -/

noncomputable section

open TopologicalSpace Filter CategoryTheory
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault SplittingCochains HolomorphicKernel

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  (k : Atlas (E := E) (B := B) f U V)

local notation "Amb" => Ambient (E := E) (B := B) f
local notation "hf" => HolomorphicFrames.homFrames k.baseFrame k.totalFrame

local notation "P" => verticalForms (E := E) (B := B) (f := f) k.smoothHomForms
local notation "Coeff" => TangentSequence.Coefficient (E := E) (B := B) f
local notation "Ω" => TangentForms.Omega01 (E := E) (B := B) f
local notation "df" => TangentSequence.projection (E := E) (B := B) f
local notation "W" => (B →L[ℂ] B × V)


local notation "Ω₂" => TangentForms.Omega02 (E := E) (B := B) f

/-- The exterior Dolbeault derivative on actual smooth one-forms with values
in the vertical tangent Hom bundle. -/
def exteriorDbar (hinv : k.InverseHolomorphic) (O : Opens X) :
    Section k.smoothOneForms O →ₗ[ℂ] Section k.smoothTwoForms O where
  toFun r := ⟨k.exteriorRaw O r,
    k.smoothTwoForms_of_dbarOne O r _ (k.exteriorRaw_matrix hinv O r)⟩
  map_add' r t := Subtype.ext (funext (fun x => k.chartExterior_add O r t _ x _))
  map_smul' c r := Subtype.ext (funext (fun x => k.chartExterior_smul O c r _ x _))

theorem exteriorDbar_restrict (hinv : k.InverseHolomorphic) {O J : Opens X} (j : J ≤ O)
    (r : Section k.smoothOneForms O) :
    restrict k.smoothTwoForms j (k.exteriorDbar hinv O r) =
      k.exteriorDbar hinv J (restrict k.smoothOneForms j r) :=
  Subtype.ext (funext (fun x => (k.chartExterior_restrict j r _ x _).symm))

theorem exteriorDbar_square (hinv : k.InverseHolomorphic) (O : Opens X) (s : Section P O) :
    k.exteriorDbar hinv O (k.canonicalDbar hinv O s) = 0 :=
  Subtype.ext (funext (fun x => k.chartExterior_square hinv O s _ x _))

/-- Both differentials of the adapted Dolbeault complex are computed from
the local Fréchet derivative. -/
def exteriorCalculus (hinv : k.InverseHolomorphic) : Calculus k :=
  k.calculusOfPositiveDegree hinv k.smoothTwoForms (k.exteriorDbar hinv)
    (k.exteriorDbar_restrict hinv) (k.exteriorDbar_square hinv)

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
