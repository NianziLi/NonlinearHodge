import NonlinearBKNMorphism.Geometry.Correspondence.KPullback
import NonlinearBKNMorphism.Geometry.Correspondence.ProperIdentities
import NonlinearBKNMorphism.Geometry.Coupling.FullDomain

/-!
# Section identities for a specified comoment

No properness of the projection is required. The family of domains can
be smaller than the whole Hamiltonian algebra. When it contains every
Hamiltonian field, a closed inducing form suffices to account for the
curvature.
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

local instance genIdentityRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance genIdentityReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

open Subfibrations

namespace SectionAction

variable {m : FiberComoment B V P.f}
    (a : SectionAction.{u,v,w,z,j} g H θ θbar m F)

local notation "c₀" => a.presentation

/-- The two forms used in the second identity are related by pullback
and their exterior derivatives agree with this same operation. -/
def AlphaSpec : Prop :=
  (∀ (x : X) (b : B), FiberComoment.along P.f (kField θ θbar b) (P.f x) ∈ m.space (P.f x)) ∧
  (∀ x v, totalAlpha c₀ x v = m.value (kField θ θbar (Global.D (B × V) B P.f x v)) x) ∧
  PrimitiveOf (totalAlpha c₀) (derivativeOne (totalAlpha c₀)) ∧
  ∀ u : SmoothSection B V P.f,
    (fun s => (totalAlpha c₀ (u.map s)).comp (Global.D B (B × V) u.map s)) = sectionAlpha c₀ u ∧
    derivativeOne (sectionAlpha c₀ u) = pullTwo B u.map (derivativeOne (totalAlpha c₀))

omit [FiniteDimensional ℂ F] in
theorem alpha_spec {Ω : Subfibrations.TwoForm (B × V) X} (h : m.HamiltonianLaw Ω) :
    a.AlphaSpec :=
  ⟨fun x r => (kField_moment c₀ a.action.toFiberAction x r).1,
    totalAlpha_moment c₀ a.action.toFiberAction,
    totalAlpha_primitive c₀ a.action.toFiberAction a.conjugate h,
    fun u => ⟨sectionAlpha_pull c₀ u,
      sectionAlpha_derivative_pull c₀ u a.action.toFiberAction a.conjugate h⟩⟩

end SectionAction

namespace HolomorphicAxes

variable [ConnectedSpace Y] {Ω : Subfibrations.TwoForm (B × V) X}
    {m : FiberComoment B V P.f}
    (q : (x : X) → HolomorphicAxes H θ θbar m x (U x) (ι x))
    (hl : RelativeLaw g m) (hp : m.Parallel H) (he : Equivariant g m)
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (ho : SmoothTwo Ω) (hc : ClosedTwo Ω)

include hl ind ho hc in
theorem identities (hd : CurvatureInDomain H m) :
    let a := SectionAction.of_axes q hp he hd
    a.AlphaSpec ∧ ∃! ζ : Subfibrations.TwoForm B S, SmoothTwo ζ ∧ ClosedTwo ζ ∧
      Corrected a.presentation Ω ζ ∧ a.Identities Ω ζ :=
  let a := SectionAction.of_axes q hp he hd
  ⟨a.alpha_spec ((relativeLaw_iff ind).mp hl),a.identities hl hp ind ho hc⟩

include hl in
theorem identities_full (full : IncludesHamiltonians P g H m) :
    let a := SectionAction.of_axes q hp he (full_curvature_in_domain P g H full ind ho hc)
    a.AlphaSpec ∧ ∃! ζ : Subfibrations.TwoForm B S, SmoothTwo ζ ∧ ClosedTwo ζ ∧
      Corrected a.presentation Ω ζ ∧ a.Identities Ω ζ :=
  identities q hl hp he ind ho hc (full_curvature_in_domain P g H full ind ho hc)

end HolomorphicAxes

namespace ProperAxes

variable [ConnectedSpace Y] {Ω : Subfibrations.TwoForm (B × V) X}
    {q : (x : X) → AdaptedCoordinates (P := P) H x (U x) (ι x)}
    (d : ProperAxes g H θ θbar q)
    (hp : IsProperMap P.f)
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (ho : Subfibrations.SmoothTwo Ω) (hc : Subfibrations.ClosedTwo Ω)

theorem identities_with_alpha :
    let a := d.sectionAction hp ind ho hc
    a.AlphaSpec ∧ ∃! ζ : Subfibrations.TwoForm B S, SmoothTwo ζ ∧ ClosedTwo ζ ∧
      Corrected a.presentation Ω ζ ∧ a.Identities Ω ζ :=
  let l := laws hp ind ho hc
  HolomorphicAxes.identities (d.axes hp ind ho hc) l.1 l.2.1 l.2.2.1 ind ho hc l.2.2.2

end ProperAxes

end NonlinearBKNMorphism.Graphs.Hamiltonian
