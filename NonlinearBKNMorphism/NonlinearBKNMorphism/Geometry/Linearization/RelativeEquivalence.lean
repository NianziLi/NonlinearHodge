import NonlinearBKNMorphism.Geometry.Linearization.RelativeRealHiggs
import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicRelativeAtlas
import NonlinearBKNMorphism.Geometry.Correspondence.GeneratorCriterion

/-!
# From vertical holomorphic coefficients to the intrinsic Higgs condition

Apply the quotient bracket test to a smooth representative of the
given Higgs field in the intrinsic system of fiber coordinates.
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

open Graphs


open Graphs.Hamiltonian

theorem relativeField_iff [PreconnectedSpace Y] (H : RealConnection B V P.f) :
    RelativeField θ ↔ (realHiggs P θ).Relative := by
  refine ⟨RelativeField.real_relative,fun hr => ?_⟩
  obtain ⟨U,ι,⟨q⟩⟩ := adapted_of_bundle P H
  let R : (y : X) → B → P.T10 y := fun y b => θ.field y b
  have ht (x : X) (b : B) :
      DifferentiableAt ℂ ((q x).fiberReading R b) (q x).point.2 := by
    let d := q x
    let t := d.point
    let i := d.index
    have hy : t ∈ (d.productChart i).c.target := ⟨d.charts.mem i d.mem,d.mem⟩
    apply (hr (d.productChart i) t hy b).congr_of_eventuallyEq
    have h : Tendsto (fun z => (t.1,z)) (𝓝 t.2) (𝓝 t) :=
      continuousAt_const.prodMk_nhds continuousAt_id
    filter_upwards [h.eventually ((U x).isOpen.eventually_mem d.mem)] with z hz
    have hw := (d.charts.p i).map_source (d.charts.mem i hz)
    exact (d.read_snd i hw (realVertical P _ (R _ b)).val).symm
  have h := AdaptedCoordinates.preserves_vertical q ht
  intro a x ha
  exact h x a _ (θ.smooth (fun y => a (P.f y)) x ha) (Filter.Eventually.of_forall fun _ => rfl)

end NonlinearBKNMorphism.Linearization.Curved
