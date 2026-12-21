import NonlinearBKNMorphism.Geometry.Correspondence.SectionAction
import NonlinearBKNMorphism.Geometry.Correspondence.SectionIdentities
import NonlinearBKNMorphism.Geometry.Correspondence.ProperAxes

/-!
# Curvature identities for sections on proper bundles

The correction is a single closed form on the base, common to
both identities, all smooth sections and every choice of frame.
Properness is needed only to construct the normalized comoment.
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

local instance sectionIdRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance sectionIdReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

open Subfibrations SmoothMorphism Transgression

variable {m : FiberComoment B V P.f}
    (a : SectionAction.{u,v,w,z,j} g H θ θbar m F)

namespace SectionAction

local notation "c₀" => a.presentation
local notation "A₀" => RealConnection.quotientPartial P H
local notation "D₀" => RealConnection.quotientDbar P H

/-- Both curvature identities for every section, using the actual
quotient operators. In a unitary frame the sums are the Hermitian
norms and contractions. -/
def Identities (Ω : Subfibrations.TwoForm (B × V) X) (ζ : Subfibrations.TwoForm B S) : Prop :=
  ∀ u : SmoothSection B V P.f,
    let e₀ := fun s => fiberEquiv (verticalModel g (u.map s))
    let δ₀ := fun s r => BundleDirection.inModel (Presentation.direction (c₀ (u.map s)) r)
      (verticalModel g (u.map s))
    PrimitiveOf (sectionAlpha c₀ u) (derivativeOne (sectionAlpha c₀ u)) ∧
    (∀ (s : S) (r : B),
      let d := δ₀ s r
      diag (d.curvature - d.pseudoPrime - d.pseudoDouble) ∈ (c₀ (u.map s)).ham ∧
      diag (d.pseudoPrime - d.pseudoDouble) ∈ (c₀ (u.map s)).ham) ∧
    ∀ {n : ℕ} (fr : S → Module.Basis (Fin n) ℂ B) (s : S),
      let k := sectionComponents P u A₀ D₀ θ θbar fr e₀
      Frame.prime k s - Frame.doublePrime k s =
        contraction (fr s) (sectionForm u (fun x => bilinear (Global.val Ω x)) s) +
        (∑ i, let d := δ₀ s (fr s i)
              d.μ (diag (d.curvature - d.pseudoPrime - d.pseudoDouble))) -
          contraction (fr s) (fun v w => Global.val ζ s ![v,w]) ∧
      Frame.conjugate k s - Frame.energy k s =
        -2 * contraction (fr s) (fun v w =>
          Global.val (derivativeOne (sectionAlpha c₀ u)) s ![v,w]) +
        2 * (∑ i, let d := δ₀ s (fr s i)
                  d.μ (diag (d.pseudoPrime - d.pseudoDouble)))

variable [ConnectedSpace Y] {Ω : Subfibrations.TwoForm (B × V) X}

omit [FiniteDimensional ℂ F] in
theorem identities (law : RelativeLaw g m) (par : m.Parallel H)
    (ind : Induces g H (fun x => bilinear (Global.val Ω x)))
    (ho : SmoothTwo Ω) (hc : ClosedTwo Ω) :
    ∃! ζ : Subfibrations.TwoForm B S, SmoothTwo ζ ∧ ClosedTwo ζ ∧
      Corrected c₀ Ω ζ ∧ a.Identities Ω ζ := by
  have hl := (relativeLaw_iff ind).mp law
  have orth : ∀ x v w, Global.D (B × V) B P.f x w = 0 →
      Global.val Ω x ![H.lift x v,w] = 0 := fun x v w hw => ind.orthogonal x v ⟨w,hw⟩
  obtain ⟨ζ,⟨hζ,cl,corr⟩,uniq⟩ := bundle_minimal_closed a.action.represents hl par ho hc orth
  refine ⟨ζ,⟨hζ,cl,corr,?_⟩,fun η hη => uniq η ⟨hη.1,hη.2.1,hη.2.2.1⟩⟩
  intro u
  refine ⟨sectionAlpha_primitive c₀ u a.action.toFiberAction a.conjugate hl,
    curvature_terms_mem c₀ u,?_⟩
  intro n fr s
  exact ⟨prime_curvature c₀ u ind A₀ D₀ (RealConnection.inducesPartial P H)
      (RealConnection.inducesDbar P H) fr corr s,
    conjugate_curvature c₀ u a.action.toFiberAction a.conjugate hl par ind A₀ D₀
      (RealConnection.inducesPartial P H) (RealConnection.inducesDbar P H) fr s⟩

end SectionAction

namespace ProperAxes

variable [ConnectedSpace Y] {Ω : Subfibrations.TwoForm (B × V) X}
    {q : (x : X) → AdaptedCoordinates (P := P) H x (U x) (ι x)}
    (d : ProperAxes g H θ θbar q)
    (hp : IsProperMap P.f)
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (ho : Subfibrations.SmoothTwo Ω) (hc : Subfibrations.ClosedTwo Ω)

def sectionAction :
    SectionAction.{u,v,w,z,j} g H θ θbar (moment hp ind ho hc) F :=
  let l := laws hp ind ho hc
  SectionAction.of_axes (d.axes hp ind ho hc) l.2.1 l.2.2.1 l.2.2.2

/-- Theorem 1.8 for proper bundles, without harmonicity or any
compactness or balance assumption on the base. -/
theorem identities :
    let a := d.sectionAction hp ind ho hc
    ∃! ζ : Subfibrations.TwoForm B S, SmoothTwo ζ ∧ ClosedTwo ζ ∧
      Corrected a.presentation Ω ζ ∧ a.Identities Ω ζ :=
  let l := laws hp ind ho hc
  (d.sectionAction hp ind ho hc).identities l.1 l.2.1 ind ho hc

end ProperAxes
end NonlinearBKNMorphism.Graphs.Hamiltonian
