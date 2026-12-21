import NonlinearBKNMorphism.Geometry.Subfibrations.ParameterGeometry
import NonlinearBKNMorphism.Geometry.Subfibrations.ParameterStable
import NonlinearBKNMorphism.Geometry.Subfibrations.FunctionLifting
import NonlinearBKNMorphism.Geometry.Subfibrations.HamiltonianCoordinates

/-! Lemma 5.25 on the full Hamiltonian bundle. We use the space of smooth
real functions modulo fiberwise constants, anchored at a point. Compactness
and a choice of mean are unnecessary. -/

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
local instance smHamModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance smHamModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance smHamSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance smHamSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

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


open Graphs GeometricData
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators

variable (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (m : FiberComoment B V P.f)
    [PreconnectedSpace Y] (full : FullDomain g H m)
local notation "L" => connection P p hp H
local notation "g₁" => metric P p hp g
local notation "μ" => comoment P p m hp



include full in
theorem function_parameters
    (h : letI := atlas P p hp
         letI := manifold P p hp
         ∀ r (A : C → E), (μ).Admissible A r → ∀ z, z ∈ (chartAt D r).source →
           pushField P p hp z rfl (FiberComoment.along π₁ A z) ∈ exactDomain P g H (p z)) :
    InFunctions P p hp m := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro r A ha y hy
  obtain ⟨U,e,hu,tr⟩ := P.locallyTrivial (p y)
  obtain ⟨O,F,ho,hs,_,had,hrec,hreg⟩ :=
    hamiltonian_coordinates (D := D) (M := M) P g H m full tr hu
  apply coordinates_of_potential P p hp m g H tr r y hy O F ho hs hu had hrec (hreg y) A ha
  filter_upwards [(chartAt D r).open_source.eventually_mem hy] with z hz
  exact h r A ha z hz

variable (hdom : ∀ s, m.space s ≤ exactDomain P g H s)
include full hdom

/-- All smooth sections of the full domain have local smooth coordinates in
the Hamiltonian functions. The differential of p need not have constant rank. -/
theorem full_parameters : ParameterFrames P p hp m := by
  apply InFunctions.frames
  apply function_parameters P p hp g H m full
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro r A ha z hz
  obtain ⟨x,hx⟩ := P.surjective (p z)
  let t : C := ⟨(z,x),hx.symm⟩
  exact hdom (p z) ((ha t hz).2.2 _ rfl)

theorem full_stable (hs : StableDomain (P := P) H m) :
    letI := atlas P p hp
    letI := manifold P p hp
    StableDomain (P := Q) L μ :=
  stable_smooth_family P p hp m H hs (full_parameters P p hp g H m full hdom)

variable (hμ : SmoothComoment P m D M)

include hμ in
/-- Smoothness and equivariance of a comoment pull back independently of parallelism. -/
theorem full_equivariant (hv : RelativeLaw g m) (he : Equivariant g m) :
    letI := atlas P p hp
    letI := manifold P p hp
    RelativeLaw (P := Q) g₁ μ ∧ Equivariant (P := Q) g₁ μ := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  have ht := full_parameters P p hp g H m full hdom
  exact ⟨vertical_smooth_family P p hp m hv hμ ht,
    equivariant_iff_fiber.mpr (equivariant_smooth_family P p hp m H (equivariant_iff_fiber.mp he) ht)⟩

include hμ in
theorem full_parallel_law (hv : RelativeLaw g m) (ha : m.Parallel H) :
    letI := atlas P p hp
    letI := manifold P p hp
    (μ).Parallel L :=
  parallel_smooth_family P p hp m H hv ha hμ (full_parameters P p hp g H m full hdom)

end NonlinearBKNMorphism.Subfibrations.Cartesian
