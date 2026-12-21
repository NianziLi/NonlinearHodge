import NonlinearBKNMorphism.Geometry.Coupling.RealFiberMetric
import NonlinearBKNMorphism.Geometry.Coupling.SymplecticSlice

/-!
# Real parametrizations of fibers for the coupling integral

A smooth bundle trivialization gives a symplectic slice and a homeomorphism
from the typical fiber to the corresponding level set. Properness of the
projection implies compactness of the typical fiber.
-/

noncomputable section
open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Coupling.Global.RealFiber

open Bochner Graphs.Hamiltonian
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]

variable (P : ComplexFiberBundleOver B V X S Y)
    (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    {U : Set S} {e : OpenPartialHomeomorph X (S × Y)}
    (tr : SmoothTrivialization (B := B) (V := V) P.f U e)
    {s : S} (hs : s ∈ U)

/-- The fiber as a topological subspace of the total space. -/
def homeomorph : Y ≃ₜ {x : X // P.f x = s} where
  toEquiv := equiv P tr hs
  continuous_toFun := (smooth P tr hs).continuous.subtype_mk _
  continuous_invFun := by
    have h : MapsTo (Subtype.val : {x : X // P.f x = s} → X) univ e.source := by
      intro x _
      rw [tr.source_eq, mem_preimage, x.property]
      exact hs
    exact continuousOn_univ.mp (e.continuousOn.snd.comp continuous_subtype_val.continuousOn h)

@[simp] theorem homeomorph_apply (y : Y) :
    (homeomorph P tr hs y).val = incl e s y := rfl

/-- A symplectic model of the given fiber in a specified trivialization. -/
def sliceOfTrivialization : SymplecticSlice V Y P.f s (connectionTwo g H) where
  e := equiv P tr hs
  smooth := smooth P tr hs
  metric := metric g tr hs
  J := J P tr hs
  square := J_sq P tr hs
  compatible := metric_J g H tr hs

@[simp] theorem sliceOfTrivialization_incl (y : Y) :
    (sliceOfTrivialization P g H tr hs).incl y = e.symm (s,y) := rfl

/-- Choose a smooth real trivialization independently at each base point. -/
def slice (s : S) : SymplecticSlice V Y P.f s (connectionTwo g H) :=
  let h := (P.locallyTrivial s).choose_spec.choose_spec
  sliceOfTrivialization P g H h.2 h.1

/-- A single compact level set suffices to prove that the typical fiber is compact. -/
theorem compact (hp : IsProperMap P.f) (s : S) : CompactSpace Y := by
  obtain ⟨U,e,hs,tr⟩ := P.locallyTrivial s
  let : CompactSpace {x : X // P.f x = s} :=
    isCompact_iff_compactSpace.mp (hp.isCompact_preimage (isCompact_singleton (x := s)))
  exact (homeomorph P tr hs).symm.compactSpace

end NonlinearBKNMorphism.Coupling.Global.RealFiber
