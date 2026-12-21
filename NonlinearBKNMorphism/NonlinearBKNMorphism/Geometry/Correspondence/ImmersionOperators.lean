import NonlinearBKNMorphism.Geometry.Correspondence.ImmersionSmooth
import NonlinearBKNMorphism.Geometry.Correspondence.IntegrableAtlas

/-!
# Regularity of tensors induced by a fiberwise immersion

A smooth field in the target can be restricted along the immersion
when its value is tangent. For an endomorphism we use the actual
chart expression of the target quotient operator on vectors along
the immersion. The target need not be integrable.
-/

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs
open ComplexCoordinates

set_option maxHeartbeats 800000

universe u v v' w z z'
variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}
  {I : TotalJ P} {K : TotalJ Q}

open ComplexFiberBundle.Geometry.DolbeaultOperators
open Linearization.Curved Sections

namespace SmoothMorphism

local instance rankReal : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local notation "M" => B × V
local notation "N" => B × W
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IZ" => 𝓘(ℝ,B × W)

variable (F : SmoothMorphism P Q) (hi : F.FiberImmersion)
include hi

theorem detect (x : X) (A : (y : X) → RealT B V y) :
    SmoothTangentAt B V A x ↔
    ContMDiffAt IX IZ ∞ (fun y => realD N N (chartAt N (F.map x))
      (F.map y) (F.d y (A y))) x :=
  Immersed.smooth_along_iff F.smooth (F.immersion hi x) A

theorem smooth_related (A : (y : X) → RealT B V y) (G : (y : Z) → RealT B W y)
    (h : ∀ y, F.d y (A y) = G (F.map y)) (x : X) (hg : SmoothTangentAt B W G (F.map x)) :
    SmoothTangentAt B V A x := by
  apply (F.detect hi x A).mpr
  simp only [h]
  exact hg.comp x (F.smooth x)

theorem smooth_structure {D : QuotientDbar Q}
    (hp : F.Pseudoholomorphic I (dolbeaultJ Q D))
    (A : (y : X) → RealT B V y) (x : X) (hA : SmoothTangentAt B V A x) :
    SmoothTangentAt B V (fun y => I.J y (A y)) x := by
  let p := F.map x
  let c := chartAt N p
  have hx : p ∈ c.source := mem_chart_source _ _
  have dc := DolbeaultModel.forward p hx
  have hj := (DolbeaultModel.smooth Q D p).contDiffAt (c.open_target.mem_nhds (c.map_source hx))
  have hg := hj.comp_contMDiffAt (f := c ∘ F.map) (x := x) (dc.comp x (F.smooth x))
  apply (F.detect hi x _).mpr
  apply (hg.clm_apply ((F.detect hi x A).mp hA)).congr_of_eventuallyEq
  filter_upwards [(F.smooth x).continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hx)]
    with y hy
  have eq := inCoordinates_apply (dolbeaultJ Q D).endomorphism p (x := F.map y)
    hy (F.d y (A y))
  exact (congrArg (realD N N c (F.map y)) (hp y (A y))).trans eq.symm

end SmoothMorphism
end NonlinearBKNMorphism.Graphs
