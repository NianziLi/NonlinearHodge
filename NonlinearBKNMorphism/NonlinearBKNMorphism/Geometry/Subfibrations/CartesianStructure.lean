import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianBundle
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianConnection
import NonlinearBKNMorphism.Geometry.Correspondence.QuotientOperators
import NonlinearBKNMorphism.Geometry.Correspondence.OperatorOfTotalJ

/-!
# The quotient operator of a Cartesian pullback

The total almost complex structure on the pullback is the restriction
of the product structure. A lifted real connection inducing the ambient
operator induces precisely this structure, including at critical points
of the base map.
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

variable (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)

def pullJ (hp : ContMDiff IM IS ∞ p) (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)
    (I : TotalJ P) :
    letI := atlas P p hp
    letI := manifold P p hp
    TotalJ (bundle P p hp) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  exact
    { J := (almost P p hp hol I).J
      square := (almost P p hp hol I).sq
      vertical := fun t => almost_vertical P p hp t hol I
      base := fun t v => congrArg Prod.fst (almost_val P p hp t hol I v) }

variable (H : RealConnection B V P.f)

theorem pullJ_horizontal (t : C) (v : D) :
    letI := atlas P p hp
    letI := manifold P p hp
    (pullJ P p hp hol (Graphs.inducedJ P H)).J t ((connection P p hp H).lift t v) =
      (connection P p hp H).lift t (Complex.I • v) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  apply (tangentEquiv P p hp t).injective
  apply Subtype.ext
  refine (almost_val P p hp t hol (Graphs.inducedJ P H)
    (lift P p hp t (realHorizontal P H) v)).trans ?_
  rw [lift_val]
  refine Eq.trans ?_ (lift_val P p hp t (realHorizontal P H) (Complex.I • v)).symm
  refine Prod.ext rfl ?_
  have he : realD D B p t.val.1 (Complex.I • v) =
      Complex.I • realD D B p t.val.1 v :=
    complexJ_mfderiv (hol t.val.1) ((hp _).mdifferentiableAt (by simp)) v
  change splitJ P H t.val.2 (H.lift t.val.2 (realD D B p t.val.1 v)) =
    H.lift t.val.2 (realD D B p t.val.1 (Complex.I • v))
  rw [splitJ_lift,he]

theorem quotient_pullback (d : QuotientDbar P) (hd : InducesDbar P H d) :
    letI := atlas P p hp
    letI := manifold P p hp
    dolbeaultJ (bundle P p hp)
      (RealConnection.quotientDbar (bundle P p hp) (connection P p hp H)) =
        pullJ P p hp hol (dolbeaultJ P d) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  let Q := bundle P p hp
  let L := connection P p hp H
  rw [← inducedJ_eq_dolbeault (P := Q) L _ (RealConnection.inducesDbar Q L),
    ← inducedJ_eq_dolbeault (P := P) H d hd]
  have e : (pullJ P p hp hol (Graphs.inducedJ P H)).J = (Graphs.inducedJ Q L).J :=
    funext fun t => LinearMap.ext
      (Graphs.inducedJ_unique Q L _ (pullJ_horizontal P p hp hol H) t)
  suffices ∀ i j : TotalJ Q, i.J = j.J → i = j from this _ _ e.symm
  rintro ⟨i,_,_,_⟩ ⟨j,_,_,_⟩ hij
  cases hij
  rfl

end Cartesian
end NonlinearBKNMorphism.Subfibrations
