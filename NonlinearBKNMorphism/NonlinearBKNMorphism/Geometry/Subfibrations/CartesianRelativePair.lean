import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianFamily
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianFields
import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicOperators

/-!
# Relative holomorphicity under change of base
Both real connections in a relative pair admit relatively holomorphic
horizontal lifts. Pulling back their lifts and then taking the smooth
type decomposition gives the relative pair on the Cartesian bundle.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian

open Graphs Sections Graphs.ComplexCoordinates
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators

universe u v w z a

variable {B V D : Type u} {X : Type v} {S : Type w} {Y : Type z} {M : Type a}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (P : ComplexFiberBundleOver B V X S Y) (p : M → S)
  (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)
  (H : RealConnection B V P.f) (θ : AlmostHiggsField P)
  (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)

local instance relativePairRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance relativePairBase : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local notation "C" => Cartesian p P.f
local notation "Q" => bundle P p hp

open Graphs.Hamiltonian

set_option maxHeartbeats 1300000


open NonlinearBKNMorphism.Linearization.Curved NzLean.DifferentialGeometry.Lemma232

/-- Relative holomorphicity of the two quotient lifts survives arbitrary
smooth base change. -/
theorem pull_relative_lifts [PreconnectedSpace Y]
    (ha : RelativeLift (RealConnection.quotientPartial P H))
    (hd : Lifting (RealConnection.quotientDbar P H)) :
    letI := atlas P p hp
    letI := manifold P p hp
    RelativeLift (RealConnection.quotientPartial Q (connection P p hp H)) ∧
      Lifting (RealConnection.quotientDbar Q (connection P p hp H)) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  obtain ⟨O,ι,⟨c⟩⟩ := adapted_of_bundle P H
  let O' := fun t : C => PullFamily.regionOpens P p t hp (O t.val.2)
  let ι' := fun t : C => ι t.val.2
  let d : (t : C) → AdaptedCoordinates (P := Q) (connection P p hp H) t (O' t) (ι' t) :=
    fun t => PullFamily.adapted P p hp t (c t.val.2)
  apply (AdaptedCoordinates.relative_quotients_iff d (connection P p hp H)).mp
  intro t
  have h := (AdaptedCoordinates.relative_quotients_iff c H).mpr ⟨ha,hd⟩
  exact PullFamily.relative P p hp t (c t.val.2) H (h t.val.2)


theorem pullRelativePair [PreconnectedSpace Y] (r : RelativePair H θ θbar) :
    letI := atlas P p hp
    letI := manifold P p hp
    RelativePair (P := Q) (connection P p hp H) (pullHiggs P p hp H θ θbar r.conjugate)
      (pullConjugate P p hp H θ θbar r.conjugate) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  let K := totalConnection P H θ θbar r.conjugate
  have hr : RelativePair H (ConnectionFields.theta P H K)
      (ConnectionFields.thetaBar P H K) := by
    have he := (ConnectionFields.equivalence P H).apply_symm_apply ⟨θ,θbar,r.conjugate⟩
    have h₁ : ConnectionFields.theta P H K = θ := congrArg Prod.fst he
    have h₂ : ConnectionFields.thetaBar P H K = θbar :=
      congrArg (fun a => a.2.val) he
    rw [h₁,h₂]
    exact r
  obtain ⟨⟨ha,hd⟩,⟨ha',hd'⟩⟩ := RelativePair.connections_iff.mp hr
  exact (RelativePair.connections_iff (P := Q)
    (H := connection P p hp H) (K := connection P p hp K)).mpr
      ⟨pull_relative_lifts P p hp H ha hd,pull_relative_lifts P p hp K ha' hd'⟩


end NonlinearBKNMorphism.Subfibrations.Cartesian

