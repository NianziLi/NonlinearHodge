import NonlinearBKNMorphism.Geometry.Correspondence.ComomentIdentities
import NonlinearBKNMorphism.Geometry.Correspondence.AllSectionsFamilies

/-!
# Simultaneous identities and degree criteria

The correction in the pointwise identities for sections is the same
form on the base that occurs in the degree criterion for every section,
holomorphic lift and immersed family.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z j l k p

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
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

open Bochner GeometricData MeasureTheory

local instance simultaneousRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance simultaneousReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

open Subfibrations

local instance criteriaB : MeasurableSpace B := borel B
local instance criteriaS : MeasurableSpace S := borel S
local instance criteriaBB : BorelSpace B := ⟨rfl⟩
local instance criteriaBS : BorelSpace S := ⟨rfl⟩

namespace UnifiedCharts

variable (a : UnifiedCharts.{u,v,w,z,j} g H θ θbar F)

def sectionAction : SectionAction.{u,v,w,z,j} g H θ θbar a.moment F where
  L := a.L
  E := a.E
  index := a.index
  presentation := a.presentation
  action := a.action
  conjugate := a.conjugate

omit [FiniteDimensional ℂ F] in
theorem same_correction {Ω : Subfibrations.TwoForm (B × V) X}
    {η ζ : Subfibrations.TwoForm B S}
    (hη : Corrected a.presentation Ω η) (hζ : Corrected a.presentation Ω ζ) : η = ζ := by
  have he : ∀ x r b, Global.val η (P.f x) ![r,b] = Global.val ζ (P.f x) ![r,b] :=
    fun x r b => (hη x r b).symm.trans (hζ x r b)
  funext s
  obtain ⟨x,rfl⟩ := P.surjective s
  apply ContinuousAlternatingMap.ext
  intro v
  have e : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [e]
  exact he x (v 0) (v 1)

variable [ConnectedSpace Y] [CompactSpace S] {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (ho : SmoothTwo Ω) (hc : ClosedTwo Ω)
    (ωS : Subfibrations.TwoForm B S) (hS : Subfibrations.Hermitian (baseComplex B S) ωS)
    (hd : ClosedPowerOn ωS (Module.finrank ℂ B - 1))

def Criteria (Ω : Subfibrations.TwoForm (B × V) X)
    (ωS : Subfibrations.TwoForm B S) (hS : Subfibrations.Hermitian (baseComplex B S) ωS) : Prop :=
  a.sectionAction.AlphaSpec ∧
  ∃! η : Subfibrations.TwoForm B S, SmoothTwo η ∧ ClosedTwo η ∧ Corrected a.presentation Ω η ∧
    a.sectionAction.Identities Ω η ∧
    HolomorphicLift.AllLiftsAny.{u,v,w,z,l,k} H θ a.conjugate Ω η ∧ ImmersedFamily.AllImmersed.{u,v,w,z,p} g H θ a.conjugate Ω η ∧
    ∀ u : SmoothSection B V P.f, Sections.IsFlat u (totalConnection P H θ θbar a.conjugate) ↔
      IsHiggsSection P u (RealConnection.quotientDbar P H) θ ∧ Bochner.wedgeDegree ωS hS
        (sectionForm u (fun x => bilinear (Global.val Ω x)) -
          (fun s r b => Global.val η s ![r,b])) = 0

omit [FiniteDimensional ℂ F] in
include ind ho hc hd in
theorem criteria : a.Criteria Ω ωS hS := by
  refine ⟨a.sectionAction.alpha_spec a.law,?_⟩
  obtain ⟨ζ,⟨_,_,corr,ids⟩,_⟩ := a.sectionAction.identities a.vertical a.parallel ind ho hc
  obtain ⟨η,⟨hs,cl,corrected,rest⟩,_⟩ := a.sections_and_familiesAll ind ho hc ωS hS hd
    (RealConnection.quotientPartial P H) (RealConnection.quotientDbar P H)
    (RealConnection.inducesPartial P H) (RealConnection.inducesDbar P H)
  rw [a.same_correction corr corrected] at ids
  exact ⟨η,⟨hs,cl,corrected,ids,rest⟩,fun ξ hξ => a.same_correction hξ.2.2.1 corrected⟩

end UnifiedCharts

variable [ConnectedSpace Y] [CompactSpace S] {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (ho : SmoothTwo Ω) (hc : ClosedTwo Ω)
    (ωS : Subfibrations.TwoForm B S) (hS : Subfibrations.Hermitian (baseComplex B S) ωS)
    (hd : ClosedPowerOn ωS (Module.finrank ℂ B - 1))

include hd in
theorem HolomorphicAxes.criteria {m : FiberComoment B V P.f}
    (q : (x : X) → HolomorphicAxes H θ θbar m x (U x) (ι x))
    (hl : RelativeLaw g m) (hp : m.Parallel H) (he : Equivariant g m)
    (h : ∀ x, (q x).coordinates.Harmonic θ θbar) :
    let a := UnifiedCharts.of_operators q hp he hl
      (Subfibrations.RestrictedMetric.preserves_of_closed P Ω ho hc ind) h
    a.Criteria Ω ωS hS :=
  (UnifiedCharts.of_operators q hp he hl
    (Subfibrations.RestrictedMetric.preserves_of_closed P Ω ho hc ind) h).criteria ind ho hc ωS hS hd

include hd in
theorem ProperAxes.criteria {q : (x : X) → AdaptedCoordinates (P := P) H x (U x) (ι x)}
    (d : ProperAxes g H θ θbar q) (hp : IsProperMap P.f)
    (h : ∀ x, (q x).Harmonic θ θbar) :
    (d.unified hp ind ho hc h).Criteria Ω ωS hS :=
  (d.unified hp ind ho hc h).criteria ind ho hc ωS hS hd

end NonlinearBKNMorphism.Graphs.Hamiltonian
