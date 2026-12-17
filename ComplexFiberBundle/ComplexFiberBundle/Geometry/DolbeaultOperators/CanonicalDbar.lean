import ComplexFiberBundle.Geometry.DolbeaultOperators.GeometricDbar
import ComplexFiberBundle.Geometry.AdaptedFrames.AtlasHomTransitions
import ComplexFiberBundle.Geometry.ComplexBundles.HolomorphicHomSmooth

/-! # The intrinsic degree-zero differential for a biholomorphic adapted atlas -/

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

/-- For a biholomorphic adapted atlas, degree-zero Dolbeault differentiation
is determined by the tangent map and the section itself. -/
def canonicalDbar (hinv : k.InverseHolomorphic) (O : Opens X) :=
  k.geometricDbar hinv (k.homFrameTransitions hinv) O

theorem canonicalDbar_restrict (hinv : k.InverseHolomorphic) {O J : Opens X}
    (j : J ≤ O) (s : Section P O) :
    restrict k.smoothOneForms j (k.canonicalDbar hinv O s) =
      k.canonicalDbar hinv J (restrict P j s) :=
  k.geometricDbar_restrict hinv _ j s

theorem canonicalDbar_coordinate (hinv : k.InverseHolomorphic)
    (O : Opens X) (s : Section P O) (i : ι) (x : O) (hi : x.val ∈ U.U i)
    (a : B × Module.Dual ℂ V) (v : B × V) :
    (k.tests hinv).test i ⟨x.val,hi⟩ a v ((k.canonicalDbar hinv O s).val x) =
      LocalDolbeault.dbar (coefficient (k.tests hinv) (hf) O s i a) (k.chart i x.val) v :=
  k.geometricDbar_coordinate hinv _ O s i x hi a v

/-- The complete degree-zero calculus and adapted regularity for Theorem
3.5. Only the degree-one differential, restriction and square-zero laws
on the chosen two-forms are supplied. -/
def calculusOfPositiveDegree (hinv : k.InverseHolomorphic)
    (T : Forms (TangentForms.Omega02 (E := E) (B := B) f))
    (d₁ : ∀ O, Section k.smoothOneForms O →ₗ[ℂ] Section T O)
    (natural : ∀ {O J : Opens X} (j : J ≤ O) (r : Section k.smoothOneForms O),
      restrict T j (d₁ O r) = d₁ J (restrict k.smoothOneForms j r))
    (square : ∀ O (s : Section P O), d₁ O (k.canonicalDbar hinv O s) = 0) : Calculus k :=
  k.calculusWithGeometricDbar hinv (k.homFrameTransitions hinv)
    (k.holomorphicHom_le_smoothHom hinv) T d₁ natural square

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
