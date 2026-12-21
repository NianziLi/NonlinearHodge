import Mathlib.Geometry.Manifold.LocalDiffeomorph
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianDolbeault
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianIntegrable

/-! # Holomorphic pullback for the canonical quotient Dolbeault operator -/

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

variable (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)



theorem pullDbar_integrable (d : QuotientDbar P)
    (hd : BracketClosed B V (antiPlane P d)) :
    letI := atlas P p hp
    letI := manifold P p hp
    BracketClosed D V (antiPlane (bundle P p hp) (pullDbar P p hp hol d)) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  exact pull_integrable P p hp hol d hd _ (pullDbar_J P p hp hol d)

/-- In the integrable case the operator, the two atlases and both
holomorphic projections refer to the same pullback. -/
theorem pullDbar_holomorphic (d : QuotientDbar P)
    (hd : BracketClosed B V (antiPlane P d)) :
    let hp := Suspension.real_smooth hol
    letI := atlas P p hp
    letI := manifold P p hp
    BracketClosed D V (antiPlane (bundle P p hp) (pullDbar P p hp hol d)) ∧
      ∃ (A : Cover (dolbeaultJ P d).endomorphism (Model (B × V)))
        (T : Cover (dolbeaultJ (bundle P p hp) (pullDbar P p hp hol d)).endomorphism (Model E)),
        A.Smooth ∧ T.Smooth ∧
        (letI := T.charts
         letI := A.charts
         IsManifold 𝓘(ℂ,Model E) 1 C ∧ IsManifold 𝓘(ℂ,Model (B × V)) 1 X ∧
           MDifferentiable 𝓘(ℂ,Model E) 𝓘(ℂ,D) («over» p P.f) ∧
           MDifferentiable 𝓘(ℂ,Model E) 𝓘(ℂ,Model (B × V)) (forget p P.f)) := by
  let hp := Suspension.real_smooth hol
  let _ := atlas P p hp
  let _ := manifold P p hp
  refine ⟨pullDbar_integrable P p hp hol d hd,?_⟩
  rw [pullDbar_J]
  obtain ⟨A,hA⟩ := (DolbeaultModel.cover_iff P d).mp hd
  obtain ⟨T,hT,hM,hl,hr⟩ := pull_cover P p hp hol _ A hA
  exact ⟨A,T,hA,hT,hM,A.manifold,hl,hr⟩

omit [T2Space M] [SecondCountableTopology M] in
/-- The tangent of the forgetful map is onto exactly over regular
points of the base map. No regularity is needed on the fibers. -/
theorem forget_surjective_derivative_iff (t : C) :
    letI := atlas P p hp
    Function.Surjective (realD E (B × V) (forget p P.f) t) ↔
      Function.Surjective (realD D B p t.val.1) := by
  let _ := atlas P p hp
  constructor
  · intro h b
    obtain ⟨v,hv⟩ := submersion P t.val.2 b
    obtain ⟨w,hw⟩ := h v
    let e := tangentEquiv P p hp t
    refine ⟨(e w).val.1,?_⟩
    have h₁ := (tangentPullback_iff _ _ _).mp (e w).property
    exact h₁.trans ((congrArg (realD (B × V) B P.f t.val.2) hw).trans hv)
  · intro h v
    obtain ⟨w,hw⟩ := h (realD (B × V) B P.f t.val.2 v)
    let e := tangentEquiv P p hp t
    let z := (⟨(w,v),(tangentPullback_iff _ _ _).mpr hw⟩ : tangentPullback
      (realD D B p t.val.1).toLinearMap (bundleD (B := B) (V := V) P.f t.val.2))
    exact ⟨e.symm z,congrArg (fun r => r.val.2) (e.apply_symm_apply z)⟩

omit [T2Space M] [SecondCountableTopology M] in
/-- Rank drop on the base rules out a local diffeomorphism of total spaces. -/
theorem forget_not_localDiffeomorph (t : C)
    (h : ¬ Function.Surjective (realD D B p t.val.1)) :
    letI := atlas P p hp
    ¬ IsLocalDiffeomorphAt IE IX ∞ (forget p P.f) t := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro he
  exact h ((forget_surjective_derivative_iff P p hp t).mp
    (he.mfderivToContinuousLinearEquiv (by simp)).surjective)

end Cartesian
end NonlinearBKNMorphism.Subfibrations
