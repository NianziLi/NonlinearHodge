import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicRelativeAtlas
import NonlinearBKNMorphism.Geometry.Linearization.LiftBracket
import NonlinearBKNMorphism.Geometry.Subfibrations.BottCompatibility

/-!
# Local product charts for the intrinsic section and sub-fibration operators

Fiberwise integrability supplies the full covering used in Proposition
2.22 and Lemma 5.11. No integrability of the total space is required.
-/

noncomputable section
namespace NonlinearBKNMorphism.Linearization.Curved

open Sections TopologicalSpace
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)

open ComplexFiberBundle.Geometry.DolbeaultOperators
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open NzLean.DifferentialGeometry.Definition216
open Graphs.Hamiltonian
open private product from NonlinearBKNMorphism.Geometry.Correspondence.RelativeAtlasCoordinates

theorem product_at (x : X) : ∃ c : ProductChart P V, x ∈ c.c.source := by
  obtain ⟨a,h⟩ := adapted_at P x
  exact ⟨product (P := P) a,h⟩

/-- A cover for every smooth section, without a connection. -/
def verticalCover (u : SmoothSection B V P.f) : ProductCover P u X V where
  chart x := (product_at P x).choose
  cover s := ⟨u.map s,(product_at P (u.map s)).choose_spec⟩

variable (u : SmoothSection B V P.f)
    {A : AlmostConnection P} {D : QuotientDbar P}

local instance realManifold : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance complexFinite : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V

theorem second_intrinsic (hA : RelativeLift A) (hD : Lifting D)
    (N : FiberDerivative P) (p q : Bool) :
    let F := verticalCover P u
    let C := F.charts (F.relative_of_lifts hA hD) (N.symbols F)
    ∃! T : Charts.TypedTensor P u p q × Charts.TypedTensor P u p q,
      C.SmoothTensor T.1 ∧ C.SmoothTensor T.2 ∧
      C.RepresentsSecond p q (fun s b c => T.1 s b c) ∧
      C.RepresentsCurvature p q (fun s b c => T.2 s b c) ∧ T.1 = -T.2 :=
  (verticalCover P u).second_of_brackets hA hD N p q

end NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.Subfibrations.ImmersedFamily

open NonlinearBKNMorphism.Linearization.Curved Graphs
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.DolbeaultOperators
open scoped Manifold ContDiff Topology
universe u v w z t d
variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}


variable {E : Type d} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {T : Type t} [TopologicalSpace T] [ChartedSpace E T] [IsManifold 𝓘(ℂ,E) 1 T]
  {D : QuotientDbar P} (F : ImmersedFamily (dolbeaultJ P D) E T)

theorem intrinsic_bott
    (hu : ∀ t v, F.du t (Complex.I • v) = (dolbeaultJ P D).J (F.u t) (F.du t v))
    {x : T} {Z : ∀ t, P.T10 (F.u t)}
    (hd : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,B × V) (F.realPart (F.u x) Z) x)
    (ht : ∀ᶠ t in 𝓝 x, Z t ∈ F.tangent10 t) (v : E) :
    F.IsBott Z x v (F.pullDbar (fun t => product_at P (F.u t)) Z x v) :=
  F.pullDbar_isBott (fun t => product_at P (F.u t)) hu hd ht v

end NonlinearBKNMorphism.Subfibrations.ImmersedFamily
