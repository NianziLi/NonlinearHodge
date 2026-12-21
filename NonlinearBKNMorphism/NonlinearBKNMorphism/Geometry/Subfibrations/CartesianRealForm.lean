import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianSections
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianRealFrame
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianHarmonic
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianSlice
import NonlinearBKNMorphism.Geometry.Correspondence.RealFormGeometry

/-! Real forms and the conjugation of Proposition 5.9 under a holomorphic change of base. -/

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
local instance dataChangeModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance dataChangeModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance dataChangeSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance dataChangeSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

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



variable (H : RealConnection B V P.f) {θ : AlmostHiggsField P} (d : RealFormData P θ)
  [PreconnectedSpace Y] (hhol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)

local notation "φ" => pullHiggs P p hp H θ d.conjugate d.smooth
local notation "ψ" => pullConjugate P p hp H θ d.conjugate d.smooth

/-- Real subspaces, relative holomorphic frames and coefficients on the fiber product. -/
def pullRealForm (hhol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p) :
    letI := atlas P p hp
    letI := manifold P p hp
    RealFormData Q φ := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  exact { k := realSpace P p hp d
          totallyReal := realSpace_totallyReal P p hp d
          patch := framePatch P p d hp
          mem := fun i => d.mem (p i)
          rank := fun i => d.rank (p i)
          frame := pullFrame P p hp d
          section_mem := fun i j => pull_section P p hp H (d.patch (p i))
            (d.frame (p i) j) (d.section_mem (p i) j)
          real_mem := pullFrame_mem P p hp d
          coeff := pullCoeff P p d hp hhol
          regular := fun i j s b r hr hx => pullCoeff_regular P p hp hhol d i j s b r hr hx
          expansion := fun i y hy b => pullFrame_expansion P p hp H d hhol i y hy b }

/-- The conjugate computed using the new real form is the pullback conjugate. -/
theorem pullRealForm_conjugate :
    letI := atlas P p hp
    letI := manifold P p hp
    ψ = (pullRealForm P p hp H d hhol).conjugate := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  apply RealFormData.conjugate_unique
  intro y b
  let W : FiberSections Q y := fun t => Hamiltonian.intrinsic φ ψ t.val b
  change pushSections P p hp y W ∈ d.k (p y)
  have e : pushSections P p hp y W =
      (fun x : {x : X // P.f x = p y} =>
        Hamiltonian.intrinsic θ d.conjugate x.val (realD D B p y b)) := by
    funext x
    apply realVertical_injective P x.val
    apply Subtype.ext
    exact realField_forget P p hp H θ d.conjugate d.smooth hhol (onFiber P p y rfl x).val b
  rw [e]
  exact d.intrinsic_mem _ _

local instance pformMeasureV : MeasurableSpace V := borel V
local instance pformBorelV : BorelSpace V := ⟨rfl⟩
local instance pformMeasureY : MeasurableSpace Y := borel Y
local instance pformBorelY : BorelSpace Y := ⟨rfl⟩

/-- Every member of the pulled real form is Hamiltonian in the transported
fiber chart, even where the derivative of the base map vanishes. -/
theorem pullRealForm_hamiltonian (g : FiberwiseKahlerMetric P) (hd : d.IsHamiltonian g H) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ y, ∀ Z ∈ (pullRealForm P p hp H d hhol).k y,
      (fun t : {x : C // π₁ x = y} => ((realVertical Q t.val (Z t)).val : E)) ∈
        (slice P p hp g H y).hamiltonians := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro y Z hz
  apply (slice_hamiltonian P p hp g H y (fun t => (realVertical Q t.val (Z t)).val)).mpr
  exact ⟨fun t => (realVertical Q t.val (Z t)).property,hd (p y) (pushSections P p hp y Z) hz⟩

end NonlinearBKNMorphism.Subfibrations.Cartesian
