import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianHolomorphic
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianFiber
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianImmersion
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianVertical

/-! # Cartesian submanifold and the pullback bundle in Lemma 5.6 -/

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
  (p : M → S)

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

local notation "IC" => 𝓘(ℂ,V)
local notation "ι" => (Subtype.val : Cartesian p P.f → M × X)

/-- No full-rank hypothesis on the base map is used. The preferred chart
of the pullback has model D × V. The inclusion derivative identifies that
model with exactly the pairs satisfying the tangent constraint. -/
theorem cartesian_geometry (onto : Function.Surjective p) (d : QuotientDbar P) :
    let hp := Suspension.real_smooth hol
    letI := atlas P p hp
    letI := manifold P p hp
    let Q := bundle P p hp
    let q := pullDbar P p hp hol d
    Topology.IsClosedEmbedding ι ∧ ContMDiff IE ((IM).prod IX) ∞ ι ∧
    (∀ t, IsDiffImmersionAt IE ((IM).prod IX) ι t) ∧
    (∀ (t : C) (v : D) (w : B × V),
      (∃! a : E, mfderiv IE ((IM).prod IX) ι t a = (v,w)) ↔
        realD D B p t.val.1 v = realD (B × V) B P.f t.val.2 w) ∧
    dolbeaultJ Q q = pullJ P p hp hol (dolbeaultJ P d) ∧
    (∀ (t : C) (v : E),
      mfderiv IE ((IM).prod IX) ι t ((dolbeaultJ Q q).J t v) =
        ((complexJ D M).J t.val.1 (realD E D («over» p P.f) t v),
          (dolbeaultJ P d).J t.val.2 (realD E (B × V) (forget p P.f) t v))) ∧
    (∀ (t : C) (a : Q.T10 t), realVertical P t.val.2 (vertical10 P p hp t a) =
      fiberEquiv P p hp t (realVertical Q t a)) ∧
    Function.Surjective (forget p P.f) ∧
    PseudoHolomorphic (onTotal Q (dolbeaultJ Q q)) (complexJ D M) («over» p P.f) ∧
    PseudoHolomorphic (onTotal Q (dolbeaultJ Q q)) (onTotal P (dolbeaultJ P d)) (forget p P.f) ∧
    ∀ m : M,
      letI : ChartedSpace V {t : C // «over» p P.f t = m} := FiberSlice.atlas Q m
      letI := FiberSlice.atlas P (p m)
      IsManifold IC 1 {t : C // «over» p P.f t = m} ∧
      IsManifold IC 1 {x : X // P.f x = p m} ∧
      MDifferentiable IC IC (fiberHomeomorph p P.f m) ∧
        MDifferentiable IC IC (fiberHomeomorph p P.f m).symm := by
  let hp := Suspension.real_smooth hol
  let _ := atlas P p hp
  let _ := manifold P p hp
  let h := smooth P p hp
  have e := pullDbar_J P p hp hol d
  obtain ⟨l,r⟩ := projections_pseudo P p hp hol (dolbeaultJ P d)
  refine ⟨closed_embedding hp.continuous P.smooth.continuous,
    h.inclusion,h.immersion,?_,e,?_,vertical10_real P p hp,
    forget_surjective p P.f onto,?_,?_,fiber_biholomorphic P p hp⟩
  · intro t
    exact h.range_inclusion hp P.smooth t (submersion P t.val.2)
      (by simp only [Module.finrank_prod]; omega)
  · intro t v
    rw [e]
    exact (h.inclusion_derivative t _).trans (almost_val P p hp t hol (dolbeaultJ P d) v)
  · rw [e]
    exact l
  · rw [e]
    exact r

end Cartesian
end NonlinearBKNMorphism.Subfibrations