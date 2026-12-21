import NonlinearBKNMorphism.Geometry.Correspondence.HarmonicCharts
import NonlinearBKNMorphism.Geometry.Graphs.UnitaryFrame

/-!
# Positive source dimension in a nonzero vertical coordinate model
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
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Nontrivial F] [FiniteDimensional ℂ F]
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


attribute [local instance] chartsModule chartsTower
open SmoothMorphism

variable (q : HarmonicCharts g H θ θbar U ι)

include q in
theorem HarmonicCharts.vertical_dim_le (x : X) :
    2 * Module.finrank ℂ F ≤ Module.finrank ℝ (B × V) := by
  let t := q.charts x
  let L := (ContinuousLinearMap.snd ℝ B F).comp
    (D (B × V) (B × F) (t.charts.p t.i).symm x)
  have hs : Function.Surjective L := by
    intro y
    refine ⟨(realVertical P x (t.frame.symm y)).val, ?_⟩
    change (D (B × V) (B × F) (t.charts.p t.i).symm x _).2 = y
    rw [t.vertical, LinearEquiv.apply_symm_apply]
  let : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  have hr := LinearMap.finrank_le_finrank_of_surjective (show Function.Surjective L.toLinearMap from hs)
  rwa [← Module.finrank_mul_finrank ℝ ℂ F, Complex.finrank_real_complex] at hr

include q in
theorem HarmonicCharts.sourceDim_pos [Nonempty X] : 0 < sourceDim B V := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hl := q.vertical_dim_le x
  have hp := Module.finrank_pos (R := ℂ) (M := F)
  unfold sourceDim
  omega

end NonlinearBKNMorphism.Graphs.Hamiltonian
