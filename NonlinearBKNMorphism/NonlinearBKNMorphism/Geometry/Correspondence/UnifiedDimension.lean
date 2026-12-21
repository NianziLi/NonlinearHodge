import NonlinearBKNMorphism.Geometry.Correspondence.UnifiedCharts

/-!
# Source dimension in an arbitrary chart representation

The tangent differential is a real-linear equivalence with the
product of the base and fiber models. The degree has positive
source dimension as soon as either complex model has positive rank.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z j

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {U : X → Opens (B × F)} {ι : X → Type j} {x : X}

open Bochner GeometricData

open Subfibrations SmoothMorphism
namespace UnifiedCharts

variable [FiniteDimensional ℂ F]
    (q : UnifiedCharts.{u,v,w,z,j} g H θ θbar F)

include q

theorem source_dimension (x : X) :
    sourceDim B V = Module.finrank ℂ B + Module.finrank ℂ F := by
  let _ : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  let _ : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  have hd : Module.finrank ℝ (B × V) = Module.finrank ℝ (B × F) :=
    (q.presentation x).differential.finrank_eq
  unfold sourceDim
  rw [hd,Module.finrank_prod,← Module.finrank_mul_finrank ℝ ℂ B,
    ← Module.finrank_mul_finrank ℝ ℂ F,Complex.finrank_real_complex]
  omega

theorem positive_dimension [Nonempty X] (h : Nontrivial B ∨ Nontrivial F) :
    0 < sourceDim B V := by
  obtain ⟨x⟩ := ‹Nonempty X›
  rw [q.source_dimension x]
  rcases h with h | h
  · exact Nat.add_pos_left (Module.finrank_pos (R := ℂ) (M := B)) _
  · exact Nat.add_pos_right _ (Module.finrank_pos (R := ℂ) (M := F))

end UnifiedCharts
end NonlinearBKNMorphism.Graphs.Hamiltonian
