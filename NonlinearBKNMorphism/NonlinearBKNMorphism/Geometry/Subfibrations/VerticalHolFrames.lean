import NonlinearBKNMorphism.Geometry.Subfibrations.VerticalJacobian
import NonlinearBKNMorphism.Geometry.Subfibrations.ComplexFrames
import NonlinearBKNMorphism.Geometry.Linearization.HiggsCoefficient
import NonlinearBKNMorphism.Geometry.Linearization.FiberBracket

/-!
# Holomorphic relative tangent bundle

The vertical frames in projection charts are the actual coordinate
differentials. Their transition matrices are holomorphic in the total
space variables, without a choice of holomorphic section.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.VerticalAtlas

open Graphs Graphs.ComplexCoordinates Sections
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.DolbeaultOperators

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
  {P : ComplexFiberBundleOver B V X S Y} {d : QuotientDbar P}
  (C : BaseCover (dolbeaultJ P d)) (hC : C.toCover.Smooth)

set_option maxHeartbeats 800000

theorem read_frame (i : X) {x : X} (hx : x ∈ (C.atPoint i).e.source) (a : P.T10 x) :
    realD (B × V) (B × V) (C.atPoint i).e x (vr a.val) =
      (0,(C.product hC i).frame hx a) := by
  let A := C.product hC i
  have e := (A.push_constant hx (A.frame hx a)).1
  rw [A.constant_eq hx, LinearEquiv.symm_apply_apply] at e
  exact e

/-- Holomorphic frames on the whole total space of the fibration. -/
def frames :
    @ComplexFrames (B × V) _ _ X _ C.toCover.charts (fun x => P.T10 x) _ _ V _ _ := by
  let _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  refine @ComplexFrames.mk (B × V) _ _ X _ C.toCover.charts
    (fun x => P.T10 x) _ _ V _ _
    (fun i => (C.atPoint i).e.source)
    (fun i => (C.atPoint i).e.open_source) C.mem
    (fun i _ hi => (C.product hC i).frame hi)
    (fun i j => block (C.atPoint i) (C.atPoint j) id) ?_ ?_
  · intro i j x hi hj a
    refine read_block (f := id) mdifferentiable_id (by simp)
      (C.atPoint i) (C.atPoint j) hi hj (read_frame C hC i hi a) ?_
    rw [realD_id]
    exact read_frame C hC j hj a
  · intro i j x hi hj
    exact smooth_block (f := id) mdifferentiable_id (by simp)
      C.toCover i (C.atPoint j) hi hj

end NonlinearBKNMorphism.Subfibrations.VerticalAtlas

