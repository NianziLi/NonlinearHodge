import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalCover
import NonlinearBKNMorphism.Geometry.Subfibrations.FiberSubmanifold

/-!
# Compact complex fibers of a realized polarized family

The given product charts induce complex charts on the actual level
set. Their tangent maps identify the tangent of this level set with
the vertical tangent of the family.
-/

noncomputable section
open Filter TopologicalSpace Set
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

variable {B E X S Y : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {D : QuotientDbar P}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner

namespace VerticalDet

variable (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)
  (hD : RealizesDbar P D)

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

open Subfibrations Coupling.Global
open Graphs.Hamiltonian MetricChart
local notation "A" => B × E
local instance sliceDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

namespace Slices

/-- The fiber with its own induced complex atlas. -/
def Fiber (C : BaseCover (dolbeaultJ P D)) (_hC : C.toCover.Smooth)
    (_hD : RealizesDbar P D) (s : S) := {x : X // P.f x = s}

local notation "Level" s => {x : X // P.f x = s}
local notation "F" s => Fiber C hC hD s

instance (s : S) : TopologicalSpace (F s) := inferInstanceAs (TopologicalSpace (Level s))
instance (s : S) : T2Space (F s) := inferInstanceAs (T2Space (Level s))
instance (s : S) : SecondCountableTopology (F s) :=
  (Topology.IsEmbedding.subtypeVal (p := fun x : X => P.f x = s)).secondCountableTopology

def inc (s : S) : (F s) → X := (Subtype.val : (Level s) → X)

omit [FiniteDimensional ℂ E] in
theorem inc_eq (s : S) (x : F s) : P.f (inc C hC hD s x) = s :=
  (show Level s from x).property

instance [CompactSpace Y] (s : S) : CompactSpace (F s) := by
  obtain ⟨U,e,hs,tr⟩ := P.locallyTrivial s
  have ht (y : Y) : (s,y) ∈ e.target := by rw [tr.target_eq]; exact ⟨hs,trivial⟩
  let f (y : Y) : Level s := ⟨e.symm (s,y),by
    rw [← tr.over_base _ (e.map_target (ht y)),e.right_inv (ht y)]⟩
  have hcont : Continuous f := by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun y =>
      (e.symm.continuousAt (ht y)).comp (continuousAt_const.prodMk_nhds continuousAt_id)
  have hon : Function.Surjective f := by
    intro x
    have hx : x.val ∈ e.source := by rw [tr.source_eq,mem_preimage,x.property]; exact hs
    have he : (s,(e x.val).2) = e x.val := Prod.ext ((tr.over_base _ hx).trans x.property).symm rfl
    exact ⟨_,Subtype.ext ((congrArg e.symm he).trans (e.left_inv hx))⟩
  exact hon.compactSpace hcont

def coords (hC : C.toCover.Smooth) (hD : RealizesDbar P D) (s : S) :
    FiberCoordinates B E P.f s where
  c x := (C.atPoint x.val).e
  mem x := C.mem x.val
  forward x := hC x.val
  inverse x := (C.atPoint x.val).smooth_symm (hC x.val)
  maps x t ht := by rw [← x.property]; exact (C.projects x.val t ht).1
  projects x t ht := by
    have h := (C.projects x.val t ht).2
    rw [x.property] at h
    exact h
  linear x t ht v := by
    have h := (C.atPoint x.val).cr t ht v
    change realD A A _ t (inducedJ P D t v) = _ at h
    rw [hD] at h
    exact h

instance (s : S) : ChartedSpace E (F s) := (coords C hC hD s).charts
instance (s : S) : IsManifold 𝓘(ℂ,E) 1 (F s) := (coords C hC hD s).manifold

theorem smooth (s : S) : ContMDiff 𝓘(ℝ,E) IR ∞ (inc C hC hD s) :=
  (coords C hC hD s).smooth

theorem complex (s : S) (x : F s) (v : E) :
    Coupling.Global.D E A (inc C hC hD s) x (Complex.I • v) =
      Complex.I • Coupling.Global.D E A (inc C hC hD s) x v :=
  (coords C hC hD s).hol x v

def tangent (s : S) (x : F s) (v : E) : verticalSpace B E P.f (inc C hC hD s x) :=
  ⟨Coupling.Global.D E A (inc C hC hD s) x v,by
    have he : P.f ∘ inc C hC hD s = fun _ => s := funext (inc_eq C hC hD s)
    have d := mfderiv_comp x ((P.smooth _).mdifferentiableAt (by simp))
      (((smooth C hC hD s) x).mdifferentiableAt (by simp))
    rw [he,mfderiv_const] at d
    exact (DFunLike.congr_fun d v).symm⟩

theorem tangent_onto (s : S) (x : F s) :
    Function.Surjective (tangent C hC hD s x) := by
  intro a
  let z := inc C hC hD s x
  let v := (C.product hC z).frame (C.mem z) (graph10 P z a)
  refine ⟨v, Subtype.ext ?_⟩
  apply (Chart.left (C.atPoint z) (C.mem z)).injective
  have hv := (coords C hC hD s).velocity x v
  change realD A A (C.atPoint z).e z (tangent C hC hD s x v).val =
    (0,Coupling.Global.D E E (chartAt E x) x v) at hv
  rw [Bochner.Line.Atlas.chart_center] at hv
  have ha := total_vertical C hC z (C.mem z) (graph10 P z a)
  rw [realRepresentative_graph10] at ha
  exact hv.trans ha.symm

end Slices
end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric

