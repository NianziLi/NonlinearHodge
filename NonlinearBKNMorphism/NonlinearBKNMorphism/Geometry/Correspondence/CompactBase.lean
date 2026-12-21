import NonlinearBKNMorphism.Geometry.Correspondence.SourceCoordinates
import NonlinearBKNMorphism.Geometry.Correspondence.ProductHodge
import NonlinearBKNMorphism.Geometry.Correspondence.SmoothChartJ
import NonlinearBKNMorphism.Geometry.Correspondence.BaseRoot
import NonlinearBKNMorphism.Geometry.Correspondence.CompactProduct
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorPowerPlots

/-!
# Compact bundles with a semi-Kähler total space

In complex dimension at least two the positive root of the fiber
integral defines a smooth global Hermitian metric on the original
complex tangent bundle of the base. The equation on its fundamental
form is the vanishing of the divergence of its weighted inverse.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs

noncomputable section

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w}
  {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}

open MeasureTheory Coupling Transgression

open Sections SmoothMorphism Bochner
open NzLean.DifferentialGeometry.Definition216

namespace SourcePower

open Hamiltonian Bochner.ProductCoordinates NzLean.RelativelyKahlerFibrations.Definition42

variable (H : RealConnection B V P.f)
    (g₁ : FiberwiseKahlerMetric P)
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x))
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace S] [BorelSpace S] [Nonempty S] [CompactSpace X]

include g₁ in
/-- The bundle case of Remark 5.36 in real base dimension above two.
The choices of covers and of reference measures are internal. -/
theorem semiKahler_base (reg : Regular H h)
    (hd : ClosedPowerOn (fundamental H h) (sourceDim B V - 1))
    (hn : 0 < sourceDim B V) (hm : 2 < Module.finrank ℝ B) :
    CompactSpace S ∧ ∃ (σ : Measure S)
      (A : VolumeAtlas σ (Module.finBasis ℝ B).addHaar) (b : S → BaseHermitian B),
      BaseHermitian.BalancedIn b A := by
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  let _ : CompactSpace Y := compact_fiber P
  let _ : Nonempty Y := nonempty_fiber P
  obtain ⟨σ,δ,_,_,_,_,A,C,hA,hC,_,_,⟨R⟩⟩ :=
    exists_regular_product P (Module.finBasis ℝ B) (Module.finBasis ℝ V)
  obtain ⟨T,D,a,q⟩ := product_atlas H g₁ g₁ h R reg hn (closed_of_plots H g₁ h _ hn reg hd)
  obtain ⟨K,O,proj⟩ := product_blocks h T q.jac a D q.forward q.inverse hC.jac
    hC.forward hC.inverse q.projects q.first q.second
  let m := bundleMetric H g₁ g₁ h
  let I := inducedJ P H
  have f : K.Framed (fun x => (sourceModel m x).frame)
      (fun x j => I.J x ((sourceModel m x).frame j)) := {
    projects := proj
    first := q.first
    second := q.second
    spans := fun x => (sourceModel m x).spans
    complex := fun x j => I.base x _ }
  have hp := P.smooth.mdifferentiable (by decide)
  let L := f.complexProjection hp
  have hL := f.inverseComplex hp
  have ha : 2 < A.dim := by
    simpa only [Module.finrank_eq_card_basis A.basis, Fintype.card_fin] using hm
  exact ⟨compact_base P,σ,A,L.baseMetric hL,
    L.baseMetric_balanced hL O ha hA q.smooth (FiberBlocks.chartJ_smooth hA)⟩

end SourcePower
end
end NonlinearBKNMorphism.Graphs
