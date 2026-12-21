import NonlinearBKNMorphism.Geometry.Correspondence.ProperAxes
import NonlinearBKNMorphism.Geometry.Correspondence.AllSectionsFamilies
import NonlinearBKNMorphism.Geometry.Correspondence.QuotientOperators

/-!
# Sections of a proper harmonic bundle

Corollary 1.9 with the normalized comoment. The Dolbeault operator
and its partner are the original quotients of the real lift. The
same correction applies to all sections and to all relative dimensions.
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

universe u v w z j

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

local instance properSecRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance properSecReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

namespace ProperAxes

open Subfibrations

local instance sectionsB : MeasurableSpace B := borel B
local instance sectionsS : MeasurableSpace S := borel S
local instance sectionsBB : BorelSpace B := ⟨rfl⟩
local instance sectionsBS : BorelSpace S := ⟨rfl⟩

variable [ConnectedSpace Y] {Ω : Subfibrations.TwoForm (B × V) X}
    {q : (x : X) → AdaptedCoordinates (P := P) H x (U x) (ι x)}
    (d : ProperAxes g H θ θbar q)
    (hp : IsProperMap P.f)
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (ho : Subfibrations.SmoothTwo Ω) (hc : Subfibrations.ClosedTwo Ω)

variable [CompactSpace S]
    (h : ∀ x, (q x).Harmonic θ θbar)
    (ωS : Subfibrations.TwoForm B S) (hS : Subfibrations.Hermitian (baseComplex B S) ωS)
    (hd : ClosedPowerOn ωS (Module.finrank ℂ B - 1))

include hd in
theorem sections_and_families :
    let a := d.unified hp ind ho hc h
    ∃! η : Subfibrations.TwoForm B S, SmoothTwo η ∧ ClosedTwo η ∧ Corrected a.presentation Ω η ∧
      HolomorphicLift.AllLiftsAny H θ a.conjugate Ω η ∧ ImmersedFamily.AllImmersed g H θ a.conjugate Ω η ∧
      ∀ u : SmoothSection B V P.f, Sections.IsFlat u (totalConnection P H θ θbar a.conjugate) ↔
        IsHiggsSection P u (RealConnection.quotientDbar P H) θ ∧ Bochner.wedgeDegree ωS hS
          (sectionForm u (fun x => bilinear (Global.val Ω x)) -
            (fun s a b => Global.val η s ![a,b])) = 0 :=
  (d.unified hp ind ho hc h).sections_and_familiesAll ind ho hc ωS hS hd
    (RealConnection.quotientPartial P H) (RealConnection.quotientDbar P H)
    (RealConnection.inducesPartial P H) (RealConnection.inducesDbar P H)

include hd in
theorem sections :
    ∃! η : Subfibrations.TwoForm B S, SmoothTwo η ∧ ClosedTwo η ∧
      Corrected (d.unified hp ind ho hc h).presentation Ω η ∧
      ∀ u : SmoothSection B V P.f, Sections.IsFlat u (totalConnection P H θ θbar d.conjugate) ↔
        IsHiggsSection P u (RealConnection.quotientDbar P H) θ ∧ Bochner.wedgeDegree ωS hS
          (sectionForm u (fun x => bilinear (Global.val Ω x)) -
            (fun s a b => Global.val η s ![a,b])) = 0 := by
  have result :
    let a := d.unified hp ind ho hc h
    ∃! η : Subfibrations.TwoForm B S, SmoothTwo η ∧ ClosedTwo η ∧ Corrected a.presentation Ω η ∧
      HolomorphicLift.AllLiftsAny.{u,v,w,z,0,0} H θ a.conjugate Ω η ∧ ImmersedFamily.AllImmersed.{u,v,w,z,0} g H θ a.conjugate Ω η ∧
      ∀ u : SmoothSection B V P.f, Sections.IsFlat u (totalConnection P H θ θbar a.conjugate) ↔
        IsHiggsSection P u (RealConnection.quotientDbar P H) θ ∧ Bochner.wedgeDegree ωS hS
          (sectionForm u (fun x => bilinear (Global.val Ω x)) -
            (fun s a b => Global.val η s ![a,b])) = 0 := d.sections_and_families hp ind ho hc h ωS hS hd
  obtain ⟨η,⟨hs,cl,corr,_,_,sec⟩,_⟩ := result
  refine ⟨η,⟨hs,cl,corr,sec⟩,?_⟩
  intro ζ hζ
  have he : ∀ x a b, Global.val ζ (P.f x) ![a,b] = Global.val η (P.f x) ![a,b] :=
    fun x a b => (hζ.2.2.1 x a b).symm.trans (corr x a b)
  funext s
  obtain ⟨x,rfl⟩ := P.surjective s
  apply ContinuousAlternatingMap.ext
  intro v
  have e : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [e]
  exact he x (v 0) (v 1)

end ProperAxes
end NonlinearBKNMorphism.Graphs.Hamiltonian
