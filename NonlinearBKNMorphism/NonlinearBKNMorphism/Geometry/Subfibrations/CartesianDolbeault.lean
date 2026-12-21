import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianStructure
import NonlinearBKNMorphism.Geometry.Subfibrations.TangentDolbeault

/-!
# Intrinsic Dolbeault operator of a base change

Smoothness follows by testing both components of the pulled back
endomorphism in the tangent bundles. The quotient operator therefore
exists without choosing a real lift. When a lift is given, its pullback
gives exactly the same operator.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Graphs.Hamiltonian
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter
open scoped Manifold ContDiff Topology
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


namespace Cartesian

universe a

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (p : M → S) (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local notation "E" => D × V
attribute [local instance] baseChangeRank baseChangeReal

open Graphs
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.DolbeaultOperators

local notation "C" => Cartesian p P.f
local notation "IM" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IE" => 𝓘(ℝ,D × V)
local notation "IS" => 𝓘(ℝ,B)

set_option maxHeartbeats 1200000

variable (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p) (d : QuotientDbar P)

theorem smooth_pullJ :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ (A : (x : C) → RealT D V x) (x : C), SmoothTangentAt D V A x →
      SmoothTangentAt D V
        (fun y => (pullJ P p hp hol (dolbeaultJ P d)).J y (A y)) x := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro A x h
  have ha := (ConnectionFields.section_iff A x).mp h
  let J := pullJ P p hp hol (dolbeaultJ P d)
  have he := projections_pseudo P p hp hol (dolbeaultJ P d)
  have hs := smooth P p hp
  apply (ConnectionFields.section_iff _ x).mpr
  apply tangent_smooth_at P p hp _ x
  · have hb := ((hs.left.contMDiff_tangentMap (m := ∞) (by simp)) _).comp x ha
    apply ((tangent_base (M := M) (D := D) _).comp x hb).congr_of_eventuallyEq
    filter_upwards with y
    exact congrArg (fun a : D => (⟨y.val.1,a⟩ : TangentBundle IM M)) (he.1 y (A y))
  · have ht := ((hs.right.contMDiff_tangentMap (m := ∞) (by simp)) _).comp x ha
    apply ((tangent_dolbeault P d _).comp x ht).congr_of_eventuallyEq
    filter_upwards with y
    exact congrArg (fun a : B × V => (⟨y.val.2,a⟩ : TangentBundle IX X)) (he.2 y (A y))

theorem existsUnique_pullDbar :
    letI := atlas P p hp
    letI := manifold P p hp
    ∃! δ : QuotientDbar (bundle P p hp), dolbeaultJ (bundle P p hp) δ =
      pullJ P p hp hol (dolbeaultJ P d) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  exact DolbeaultModel.existsUnique_operator_of_smooth _ (smooth_pullJ P p hp hol d)

def pullDbar (hp : ContMDiff IM IS ∞ p) (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)
    (d : QuotientDbar P) :
    letI := atlas P p hp
    letI := manifold P p hp
    QuotientDbar (bundle P p hp) :=
  (existsUnique_pullDbar P p hp hol d).exists.choose

theorem pullDbar_J :
    letI := atlas P p hp
    letI := manifold P p hp
    dolbeaultJ (bundle P p hp) (pullDbar P p hp hol d) =
      pullJ P p hp hol (dolbeaultJ P d) :=
  (existsUnique_pullDbar P p hp hol d).exists.choose_spec

theorem pullDbar_eq (H : RealConnection B V P.f) (hd : InducesDbar P H d) :
    letI := atlas P p hp
    letI := manifold P p hp
    pullDbar P p hp hol d =
      RealConnection.quotientDbar (bundle P p hp) (connection P p hp H) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  exact (existsUnique_pullDbar P p hp hol d).unique
    (pullDbar_J P p hp hol d) (quotient_pullback P p hp hol H d hd)

end Cartesian
end NonlinearBKNMorphism.Subfibrations
