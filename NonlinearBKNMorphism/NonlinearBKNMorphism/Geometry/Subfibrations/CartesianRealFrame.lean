import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianRealSpace
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianRealCoefficients
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianFields

/-!
# Real frames and their Higgs expansions on the pullback

The base coefficients are composed with the differential of the base
map, whereas the frame vectors use the inverse vertical isomorphism.
The same fields expand both types, with the prescribed sign.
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
local instance pullFrameModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance pullFrameModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance pullFrameSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance pullFrameSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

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


open TopologicalSpace

variable (H : RealConnection B V P.f) {θ : AlmostHiggsField P} (d : RealFormData P θ)
  (hhol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)

def framePatch (hp : ContMDiff IM IS ∞ p) (i : M) : Opens M :=
  ⟨p ⁻¹' (d.patch (p i) : Set S),(d.patch (p i)).isOpen.preimage hp.continuous⟩

def pullFrame (i : M) (j : Fin (d.rank (p i))) :
    letI := atlas P p hp
    letI := manifold P p hp
    (Q).OnPreimage (framePatch P p d hp i) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro t ht
  have hy : P.f t.val.2 ∈ d.patch (p i) := by
    rw [← t.property]
    exact ht
  exact (vertical10 P p hp t).symm (d.frame (p i) j t.val.2 hy)

theorem pullFrame_mem (i : M) (j : Fin (d.rank (p i))) (y : M)
    (hy : y ∈ framePatch P p d hp i) :
    letI := atlas P p hp
    letI := manifold P p hp
    (fun t : {x : C // π₁ x = y} => pullFrame P p hp d i j t.val
      ((show y = (Q).f t.val from t.property.symm) ▸ hy)) ∈ realSpace P p hp d y := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  let W : FiberSections Q y := fun t => pullFrame P p hp d i j t.val ((show y = (Q).f t.val from t.property.symm) ▸ hy)
  change pushSections P p hp y W ∈ d.k (p y)
  have h : p y ∈ d.patch (p i) := hy
  have he : pushSections P p hp y W =
      (fun x : {x : X // P.f x = p y} => d.frame (p i) j x.val (x.property.symm ▸ h)) := by
    funext x
    exact (vertical10 P p hp (onFiber P p y rfl x).val).apply_symm_apply _
  rw [he]
  exact d.real_mem _ _ _ h

local notation "φ" => pullHiggs P p hp H θ d.conjugate d.smooth
local notation "ψ" => pullConjugate P p hp H θ d.conjugate d.smooth

theorem pullFrame_expansion (i : M) (t : C)
    (ht : t.val.1 ∈ framePatch P p d hp i) (b : D) :
    letI := atlas P p hp
    letI := manifold P p hp
    (φ).field t b = ∑ j,
      pullCoeff P p d hp hhol i j t.val.1 b • pullFrame P p hp d i j t ht := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  have hy : P.f t.val.2 ∈ d.patch (p i) := by rw [← t.property]; exact ht
  apply (vertical10 P p hp t).injective
  have h : vertical10 P p hp t ((φ).field t b) =
      θ.field t.val.2 (realD D B p t.val.1 b) :=
    realVertical_injective P _ (pullHiggs_val P p hp H θ d.conjugate d.smooth hhol t b)
  refine h.trans ((d.expansion (p i) t.val.2 hy _).trans ?_)
  let L : (Q).T10 t →ₗ[ℂ] P.T10 t.val.2 := (vertical10 P p hp t).toLinearMap
  let f (j : Fin (d.rank (p i))) : (Q).T10 t :=
    pullCoeff P p d hp hhol i j t.val.1 b • pullFrame P p hp d i j t ht
  refine Eq.trans ?_ (map_sum L f Finset.univ).symm
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Eq.trans ?_ (L.map_smul (pullCoeff P p d hp hhol i j t.val.1 b)
    (pullFrame P p hp d i j t ht)).symm
  have e : L (pullFrame P p hp d i j t ht) = d.frame (p i) j t.val.2 hy :=
    (vertical10 P p hp t).apply_symm_apply _
  rw [e]
  exact congrArg (fun s => d.coeff (p i) j s (realD D B p t.val.1 b) • d.frame (p i) j t.val.2 hy)
    t.property.symm

end NonlinearBKNMorphism.Subfibrations.Cartesian
