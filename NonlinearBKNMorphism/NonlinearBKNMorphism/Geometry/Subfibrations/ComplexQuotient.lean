import NonlinearBKNMorphism.Geometry.Subfibrations.ComplexFrames
import NonlinearBKNMorphism.Geometry.Subfibrations.ComplexFlag

/-!
The vertical bundle, relative tangent image and relative normal quotient,
with holomorphic frames and associated Mathlib vector bundles. Tangent
inclusion and the quotient projection have their fixed coordinate matrices
in every chart.
-/

noncomputable section
open Filter Set NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.Subfibrations

open Graphs Graphs.ComplexCoordinates Adapted

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] {T : Type t} [TopologicalSpace T] [ChartedSpace D T]
    {I : TotalJ P}

namespace ImmersedFamily
variable (F : ImmersedFamily I D T)
local notation "A" => B × V


open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open Sections
open NonlinearHodge.PaperGeometry

variable {W N : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup N] [NormedSpace ℂ N]


namespace HolomorphicFlag
variable {F} (C : F.HolomorphicFlag W N)

def ambient : ComplexFrames D (fun x => P.T10 (F.u x)) (W × N) :=
  ⟨C.source,C.isOpen,C.mem,C.frame,C.change,C.reads,C.regular⟩

variable {i j x : T}

/-- Restrict the first coordinate to the image of the relative differential. -/
def tangentFrame (hi : x ∈ C.source i) : F.tangent10 x ≃ₗ[ℂ] W := by
  let L := (LinearMap.fst ℂ W N).comp ((C.frame i x hi).toLinearMap.comp
    (F.tangent10 x).subtype)
  apply LinearEquiv.ofBijective L
  constructor
  · intro a b h
    exact Subtype.ext ((C.frame i x hi).injective (Prod.ext h
      (((C.tangent i x hi a.val).mp a.property).trans
        ((C.tangent i x hi b.val).mp b.property).symm)))
  · intro w
    obtain ⟨a,ha⟩ := (C.frame i x hi).surjective (w,0)
    exact ⟨⟨a,(C.tangent i x hi a).mpr (congrArg Prod.snd ha)⟩,congrArg Prod.fst ha⟩

theorem inclusion (hi : x ∈ C.source i) (a : F.tangent10 x) :
    C.frame i x hi a.val = (C.tangentFrame hi a,0) :=
  Prod.ext rfl ((C.tangent i x hi a.val).mp a.property)

/-- The last coordinate descends to the genuine normal quotient. -/
def normalFrame (hi : x ∈ C.source i) : F.normal10 x ≃ₗ[ℂ] N := by
  let L := (LinearMap.snd ℂ W N).comp (C.frame i x hi).toLinearMap
  have he : F.tangent10 x = L.ker := Submodule.ext fun a => C.tangent i x hi a
  have hs : Function.Surjective L := by
    intro n
    obtain ⟨a,ha⟩ := (C.frame i x hi).surjective (0,n)
    exact ⟨a,congrArg Prod.snd ha⟩
  exact (Submodule.quotEquivOfEq _ _ he).trans (L.quotKerEquivOfSurjective hs)

theorem projection (hi : x ∈ C.source i) (a : P.T10 (F.u x)) :
    C.normalFrame hi ((F.tangent10 x).mkQ a) = (C.frame i x hi a).2 := rfl

/-- The holomorphic bundle of relative tangent spaces. -/
def relative : ComplexFrames D (fun x => ↥(F.tangent10 x)) W := by
  let p := ContinuousLinearMap.fst ℂ W N
  let q := ContinuousLinearMap.inl ℂ W N
  refine ⟨C.source,C.isOpen,C.mem,fun _ _ hi => C.tangentFrame hi,
    fun i j x => p.comp ((C.change i j x).comp q),?_,?_⟩
  · intro i j x hi hj a
    change (C.change i j x (C.tangentFrame hi a,0)).1 = C.tangentFrame hj a
    rw [← C.inclusion hi a,C.reads i j x hi hj,C.inclusion hj a]
  · intro i j x hi hj
    exact contMDiffAt_const.clm_comp ((C.regular i j x hi hj).clm_comp contMDiffAt_const)

/-- The holomorphic bundle of normal quotients. -/
def quotient : ComplexFrames D (fun x => F.normal10 x) N := by
  let p := ContinuousLinearMap.snd ℂ W N
  let q := ContinuousLinearMap.inr ℂ W N
  refine ⟨C.source,C.isOpen,C.mem,fun _ _ hi => C.normalFrame hi,
    fun i j x => p.comp ((C.change i j x).comp q),?_,?_⟩
  · intro i j x hi hj b
    obtain ⟨a,ha⟩ := (C.frame i x hi).surjective (0,C.normalFrame hi b)
    have he : (F.tangent10 x).mkQ a = b := by
      apply (C.normalFrame hi).injective
      rw [C.projection hi,ha]
    change (C.change i j x (0,C.normalFrame hi b)).2 = C.normalFrame hj b
    rw [← ha,C.reads i j x hi hj,← C.projection hj a,he]
  · intro i j x hi hj
    exact contMDiffAt_const.clm_comp ((C.regular i j x hi hj).clm_comp contMDiffAt_const)

theorem holomorphic_bundles :
    ContMDiffVectorBundle ∞ (W × N) C.ambient.core.Fiber 𝓘(ℂ,D) ∧
    ContMDiffVectorBundle ∞ W C.relative.core.Fiber 𝓘(ℂ,D) ∧
    ContMDiffVectorBundle ∞ N C.quotient.core.Fiber 𝓘(ℂ,D) :=
  ⟨C.ambient.holomorphic_bundle,C.relative.holomorphic_bundle,C.quotient.holomorphic_bundle⟩

end HolomorphicFlag
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
