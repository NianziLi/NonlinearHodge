import NonlinearBKNMorphism.Geometry.Linearization.SectionPseudo
import NonlinearBKNMorphism.Geometry.Correspondence.RelativeHiggsField

/-!
# Comparing the two relative Higgs conditions

The coefficient of a (1,0) vertical vector in a vertical holomorphic
coordinate is the derivative of the coordinate on its real part.
-/

noncomputable section

open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Linearization.Curved

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f} {θ : AlmostHiggsField P}
  {D : QuotientDbar P} {x : X} {s : S}

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open Graphs

theorem RelativeField.real_relative (hθ : RelativeField θ) : (realHiggs P θ).Relative := by
  intro C y hy b
  let x := C.c.symm y
  have hx : x ∈ C.c.source := C.c.map_target hy
  have hs := (C.over x hx).1
  let a := C.baseFrame hs b
  have e : C.argument a (P.f x) = b := C.base_left hs b
  have h := C.higgs_relative hθ hx a
  have hc : C.c x = y := C.c.right_inv hy
  rw [hc] at h
  apply h.fiber.congr_of_eventuallyEq
  have hn : Tendsto (fun z => (y.1,z)) (𝓝 y.2) (𝓝 y) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [hn.eventually (C.c.open_target.eventually_mem hy)] with z hz
  have eq : P.f (C.c.symm (y.1,z)) = P.f x := (C.projection hz).trans (C.projection hy).symm
  unfold ProductChart.higgsLocal ProductChart.components ProductChart.contracted
  rw [eq,e]
  let t := C.c.symm (y.1,z)
  let v := θ.field t b
  let w := (realHiggs P θ).theta t b
  have hv : v.val = vec w.val ((-P.J t) w).val := by
    obtain ⟨k,hk⟩ := v.property
    have hw : w = k := Subtype.ext (by change vr v.val = _; rw [hk]; rfl)
    rw [hw]
    exact hk
  exact (C.coordinate_graph (C.c.map_target hz) w).symm.trans
    (congrArg (readCoord (fiberComponentD B V C.g t)) hv.symm)

end NonlinearBKNMorphism.Linearization.Curved
