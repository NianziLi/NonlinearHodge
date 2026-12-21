import NonlinearBKNMorphism.Geometry.Correspondence.RealFormConjugation
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianVertical
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianComoment

/-!
# Totally real spaces of vertical fields under base change

Transport is on the whole fiber. Evaluating a field at a single
point need not be injective.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian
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

universe a

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (p : M → S) (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local notation "E" => D × V
local instance pullspaceModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance pullspaceModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance pullspaceSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance pullspaceSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

local notation "C" => Cartesian p P.f
local notation "π₁" => «over» p P.f
local notation "π₂" => forget p P.f
local notation "Q" => bundle P p hp
local notation "IM" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IE" => 𝓘(ℝ,D × V)
local notation "IS" => 𝓘(ℝ,B)

open Coupling Coupling.Global
open NzLean.RelativelyKahlerFibrations.Definition42

set_option maxHeartbeats 1300000

open Graphs VectorField
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open Linearization.RealChart


open AdaptedCoordinates

def pushSections (y : M) :
    letI := atlas P p hp
    letI := manifold P p hp
    FiberSections Q y →ₗ[ℂ] FiberSections P (p y) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  let i := onFiber P p y rfl
  exact
    { toFun := fun Z x => vertical10 P p hp (i x).val (Z (i x))
      map_add' := fun U V => funext fun x => map_add (vertical10 P p hp (i x).val) _ _
      map_smul' := fun a V => funext fun x => map_smul (vertical10 P p hp (i x).val) a _ }

theorem pushSections_injective (y : M) :
    letI := atlas P p hp
    letI := manifold P p hp
    Function.Injective (pushSections P p hp y) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro Z W h
  funext t
  obtain ⟨⟨⟨a,x⟩,ha⟩,ht⟩ := t
  change a = y at ht
  subst a
  apply (vertical10 P p hp _).injective
  exact congrFun h ⟨x,ha.symm⟩

variable {θ : AlmostHiggsField P} (d : RealFormData P θ)

def realSpace (y : M) :
    letI := atlas P p hp
    letI := manifold P p hp
    Submodule ℝ (FiberSections Q y) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  exact (d.k (p y)).comap ((pushSections P p hp y).restrictScalars ℝ)

theorem realSpace_totallyReal (y : M) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ Z ∈ realSpace P p hp d y, Complex.I • Z ∈ realSpace P p hp d y → Z = 0 := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro Z h k
  apply pushSections_injective P p hp y
  rw [map_zero]
  refine d.totallyReal (p y) (pushSections P p hp y Z) h ?_
  rw [← map_smul (pushSections P p hp y)]
  exact k

end NonlinearBKNMorphism.Subfibrations.Cartesian
