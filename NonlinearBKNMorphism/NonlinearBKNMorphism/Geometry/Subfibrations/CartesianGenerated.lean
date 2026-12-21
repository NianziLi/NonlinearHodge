import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianFrameLaws
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianHarmonic

/-!
# A restricted comoment on the Cartesian bundle

The pullback respects all four comoment hypotheses and both curvature
equations whenever the original local sections generate the smooth
sections of the pulled domain.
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
local instance cgenModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance cgenModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance cgenSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance cgenSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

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
    (gen : LocallyGenerated P p hp m)
local notation "L" => connection P p hp H
local notation "g₁" => metric P p hp g
local notation "μ" => comoment P p m hp

include gen

theorem generated_laws (hv : RelativeLaw g m) (ha : m.Parallel H) (he : Equivariant g m) :
    letI := atlas P p hp
    letI := manifold P p hp
    RelativeLaw (P := Q) g₁ μ ∧ (μ).Parallel L ∧ Equivariant (P := Q) g₁ μ := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  exact ⟨vertical_generated P p hp m hv gen,parallel_generated P p hp m H hv ha gen,
    equivariant_iff_fiber.mpr (equivariant_generated P p hp m H (equivariant_iff_fiber.mp he) gen)⟩

variable [PreconnectedSpace Y] (θ : AlmostHiggsField P)
  (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
  (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)
local notation "φ" => pullHiggs P p hp H θ θbar
local notation "ψ" => pullConjugate P p hp H θ θbar

include hol

theorem generated_parallel (d : ParallelOperators g H θ θbar m) :
    letI := atlas P p hp
    letI := manifold P p hp
    ParallelOperators (P := Q) g₁ L (φ d.conjugate) (ψ d.conjugate) μ := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  obtain ⟨hv,ha,he⟩ := generated_laws P p hp g H m gen d.vertical d.parallel d.equivariant
  exact ⟨pullRelativePair P p hp H θ θbar d.toRelativePair,
    pull_domain P p hp H θ θbar d.conjugate hol d.domain,hv,ha,he,
    metric_preserved P p hp g H d.preserves,
    flat_pull P p hp H θ θbar d.conjugate hol d.flat,
    pseudoFlat_pull P p hp H θ θbar d.conjugate hol d.pseudo⟩

theorem generated_geometry {Ω : TwoForm (B × V) X}
    (d : ComomentGeometry g H θ θbar m Ω) :
    letI := atlas P p hp
    letI := manifold P p hp
    ComomentGeometry (P := Q) g₁ L (φ d.conjugate) (ψ d.conjugate) μ (pullTwo E π₂ Ω) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  obtain ⟨hv,ha,he⟩ := generated_laws P p hp g H m gen d.vertical d.parallel d.equivariant
  exact ⟨pullRelativePair P p hp H θ θbar d.toRelativePair,
    pull_domain P p hp H θ θbar d.conjugate hol d.domain,hv,ha,he,
    induced_pull P p hp g H d.induces g₁ (metric_apply P p hp g),
    SmoothTwo.pull (smooth P p hp).right d.smooth,ClosedTwo.pull (smooth P p hp).right d.closed⟩

end NonlinearBKNMorphism.Subfibrations.Cartesian
