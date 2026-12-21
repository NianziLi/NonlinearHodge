import NonlinearBKNMorphism.Geometry.Correspondence.ComomentGeometry
import NonlinearBKNMorphism.Geometry.Correspondence.FamiliesAll

/-!
# Section identities and degree criteria from the geometric operators

All conclusions use the correction determined by the original curvature
and comoment. The identities apply before either curvature is assumed
zero. The sub-fibration criterion only requires semi-Kähler metrics on
the sources.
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

universe u v w z l k p

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {m : FiberComoment B V P.f} {Ω : Subfibrations.TwoForm (B × V) X}

open Bochner GeometricData MeasureTheory

local instance intrinsicCritBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance intrinsicCritBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

local instance intrinsicCritBundleV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance intrinsicCritMeasV : MeasurableSpace V := borel V
local instance intrinsicCritMeasY : MeasurableSpace Y := borel Y
local instance intrinsicCritBorelV : BorelSpace V := ⟨rfl⟩
local instance intrinsicCritBorelY : BorelSpace Y := ⟨rfl⟩

open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

set_option maxHeartbeats 900000

local instance intrinsicCritB : MeasurableSpace B := borel B
local instance intrinsicCritS : MeasurableSpace S := borel S
local instance intrinsicCritBB : BorelSpace B := ⟨rfl⟩
local instance intrinsicCritBS : BorelSpace S := ⟨rfl⟩

theorem BaseCorrection.unique {ζ η : Subfibrations.TwoForm B S}
    (hζ : BaseCorrection (P := P) H m Ω ζ) (hη : BaseCorrection (P := P) H m Ω η) : ζ = η := by
  funext s
  obtain ⟨x,rfl⟩ := P.surjective s
  apply ContinuousAlternatingMap.ext
  intro v
  have e : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [e]
  exact (hζ x (v 0) (v 1)).symm.trans (hη x (v 0) (v 1))

namespace ComomentGeometry

variable [ConnectedSpace Y] (d : ComomentGeometry g H θ θbar m Ω)

/-- Theorem 1.8, with the two curvature identities and the actual
comoment one-form. No harmonicity assumption is needed. -/
theorem identities (hd : CurvatureInDomain H m) :
    let a := d.action hd
    a.AlphaSpec ∧ ∃! ζ : Subfibrations.TwoForm B S, SmoothTwo ζ ∧ ClosedTwo ζ ∧
      BaseCorrection (P := P) H m Ω ζ ∧ a.Identities Ω ζ := by
  let a := d.action hd
  have law := (relativeLaw_iff d.induces).mp d.vertical
  obtain ⟨ζ,⟨hs,hc,hζ,ids⟩,_⟩ := a.identities d.vertical d.parallel d.induces d.smooth d.closed
  have r := (a.corrected_iff ζ).mp hζ
  exact ⟨a.alpha_spec law,ζ,⟨hs,hc,r,ids⟩,fun η hη => hη.2.2.1.unique r⟩

/-- A comoment on all Hamiltonians requires no curvature domain test. -/
theorem identities_full (full : IncludesHamiltonians P g H m) :
    let hd := full_curvature_in_domain P g H full d.induces d.smooth d.closed
    let a := d.action hd
    a.AlphaSpec ∧ ∃! ζ : Subfibrations.TwoForm B S, SmoothTwo ζ ∧ ClosedTwo ζ ∧
      BaseCorrection (P := P) H m Ω ζ ∧ a.Identities Ω ζ :=
  d.identities (full_curvature_in_domain P g H full d.induces d.smooth d.closed)

variable (hf : Linearization.RealChart.Flat (totalConnection P H θ θbar d.conjugate))
    (h : PseudoFlat H θ)

theorem corrected_iff (ζ : Subfibrations.TwoForm B S) :
    Corrected (d.unified hf h).presentation Ω ζ ↔ BaseCorrection (P := P) H m Ω ζ := by
  have e := (d.unified hf h).sectionAction.corrected_iff (Ω := Ω) ζ
  exact e.trans (iff_of_eq (congrArg (fun m' => BaseCorrection (P := P) H m' Ω ζ)
    (d.unified_moment hf h)))

include hf h in
/-- Theorem 1.11 for all smooth holomorphic lifts and all immersed
families, including relative dimension zero. -/
theorem families :
    ∃! ζ : Subfibrations.TwoForm B S, SmoothTwo ζ ∧ ClosedTwo ζ ∧
      BaseCorrection (P := P) H m Ω ζ ∧
      HolomorphicLift.AllLiftsAny.{u,v,w,z,l,k} H θ d.conjugate Ω ζ ∧
      ImmersedFamily.AllSemiKahlerImmersedAny.{u,v,w,z,p} g H θ d.conjugate Ω ζ := by
  obtain ⟨ζ,⟨hs,hc,hζ,fam⟩,_⟩ := (d.unified hf h).familiesAll d.induces d.smooth d.closed
  have e := (d.corrected_iff hf h ζ).mp hζ
  exact ⟨ζ,⟨hs,hc,e,fam⟩,fun η hη => hη.2.2.1.unique e⟩

include hf h in
/-- Corollary 1.9, in every base dimension. -/
theorem sections [CompactSpace S]
    (ωS : Subfibrations.TwoForm B S) (hS : Subfibrations.Hermitian (baseComplex B S) ωS)
    (hd : ClosedPowerOn ωS (Module.finrank ℂ B - 1)) :
    ∃! ζ : Subfibrations.TwoForm B S, SmoothTwo ζ ∧ ClosedTwo ζ ∧
      BaseCorrection (P := P) H m Ω ζ ∧
      ∀ u : SmoothSection B V P.f, Sections.IsFlat u (totalConnection P H θ θbar d.conjugate) ↔
        IsHiggsSection P u (RealConnection.quotientDbar P H) θ ∧ Bochner.wedgeDegree ωS hS
          (sectionForm u (fun x => bilinear (Global.val Ω x)) -
            (fun s a b => Global.val ζ s ![a,b])) = 0 := by
  obtain ⟨ζ,⟨hs,hc,hζ,_,_,_,sec⟩,_⟩ :=
    (UnifiedCharts.criteria.{u,v,w,z,v,0,0,0} (d.unified hf h) d.induces d.smooth d.closed ωS hS hd).2
  have e := (d.corrected_iff hf h ζ).mp hζ
  exact ⟨ζ,⟨hs,hc,e,sec⟩,fun η hη => hη.2.2.1.unique e⟩

end ComomentGeometry

/-- On a proper bundle, the mean-zero comoment supplies all laws and
takes the curvature into its domain. -/
theorem RelativePair.identities_proper [ConnectedSpace Y]
    (q : RelativePair H θ θbar) (hp : IsProperMap P.f)
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (ho : SmoothTwo Ω) (hc : ClosedTwo Ω)
    (hm : ∀ s b, FiberComoment.along P.f (realField θ θbar b) s ∈
      (RealFiber.slice P g H s).hamiltonians) :
    let d := ComomentGeometry.proper hp q ind ho hc hm
    let a := d.action (ProperAxes.laws hp ind ho hc).2.2.2
    a.AlphaSpec ∧ ∃! ζ : Subfibrations.TwoForm B S, SmoothTwo ζ ∧ ClosedTwo ζ ∧
      BaseCorrection (P := P) H (ProperAxes.moment hp ind ho hc) Ω ζ ∧ a.Identities Ω ζ :=
  (ComomentGeometry.proper hp q ind ho hc hm).identities (ProperAxes.laws hp ind ho hc).2.2.2

end NonlinearBKNMorphism.Graphs.Hamiltonian
