import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianFullDomain
import NonlinearBKNMorphism.Geometry.Subfibrations.HamiltonianParameters

/-!
# Pullback on the domain of smooth Hamiltonian vector fields

For the domain condition only the restrictions of smooth fields to a
fiber matter. The base map may have critical points. No assumption on
the dimension of the space of Hamiltonians is made.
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
local instance domPullModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance domPullModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance domPullSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance domPullSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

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
    (hμ : SmoothComoment P m D M)
    [PreconnectedSpace Y] (hx : SmoothHamiltonianDomain P g H m)
local notation "L" => connection P p hp H
local notation "g₁" => metric P p hp g
local notation "μ" => comoment P p m hp

include hx

theorem parameter_frames_of_smooth_domain : ParameterFrames P p hp m := by
  apply InFunctions.frames
  exact function_parameters P p hp g H m hx.fullDomain
    (exact_of_smooth_domain P p hp g H m hx)

local notation "ht" => parameter_frames_of_smooth_domain P p hp g H m hx

theorem stable_of_smooth_domain (hs : StableDomain (P := P) H m) :
    letI := atlas P p hp
    letI := manifold P p hp
    StableDomain (P := Q) L μ :=
  stable_smooth_family P p hp m H hs ht

include hμ

theorem equivariant_of_smooth_domain (hv : RelativeLaw g m) (he : Equivariant g m) :
    letI := atlas P p hp
    letI := manifold P p hp
    RelativeLaw (P := Q) g₁ μ ∧ Equivariant (P := Q) g₁ μ := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  exact ⟨vertical_smooth_family P p hp m hv hμ ht,
    equivariant_iff_fiber.mpr (equivariant_smooth_family P p hp m H (equivariant_iff_fiber.mp he) ht)⟩

theorem parallel_of_smooth_domain (hv : RelativeLaw g m) (ha : m.Parallel H) :
    letI := atlas P p hp
    letI := manifold P p hp
    (μ).Parallel L :=
  parallel_smooth_family P p hp m H hv ha hμ ht

variable (θ : AlmostHiggsField P)
  (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
  (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)
local notation "φ" => pullHiggs P p hp H θ θbar
local notation "ψ" => pullConjugate P p hp H θ θbar

include hol

theorem operators_of_smooth_domain (d : ParallelOperators g H θ θbar m) :
    letI := atlas P p hp
    letI := manifold P p hp
    ParallelOperators (P := Q) g₁ L (φ d.conjugate) (ψ d.conjugate) μ :=
  parameter_parallel P p hp g H m hμ ht θ θbar hol d

theorem geometry_of_smooth_domain {Ω : TwoForm (B × V) X}
    (d : ComomentGeometry g H θ θbar m Ω) :
    letI := atlas P p hp
    letI := manifold P p hp
    ComomentGeometry (P := Q) g₁ L (φ d.conjugate) (ψ d.conjugate) μ (pullTwo E π₂ Ω) :=
  parameter_geometry P p hp g H m hμ ht θ θbar hol d

end NonlinearBKNMorphism.Subfibrations.Cartesian
