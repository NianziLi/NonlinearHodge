import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveSection
import NonlinearBKNMorphism.Geometry.Subbundles.AffineLines

/-!
# Example 4.25 in ordinary projective coordinates

For the section of the first summand in a smooth adapted unitary frame,
the pullback of the dual tautological curvature is minus the induced
Chern form. The connection and the intrinsic projective coordinates
determine both forms.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Adapted.Gauges

open Bochner MetricTensor MeasureTheory Coupling Coupling.Global Graphs.Hamiltonian Filter
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Vanishing
open Subfibrations.ImmersedFamily.Projective
open scoped Matrix Manifold Topology ContDiff InnerProductSpace LinearAlgebra.Projectivization

universe v w z

variable {B V : Type} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {U Z E : Type*} [Unique U] [DecidableEq U] [Fintype Z] [DecidableEq Z]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

local instance affineSectionBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

variable (u : SmoothSection B V P.f) (H : Gauges B S U Z)
    (e : S → OrthonormalBasis (U ⊕ Z) ℂ E)

variable {m : ℕ} (C : AffineLines P m E)
local notation "K" => (fun s => H.projectiveGauge (e s) s)
local notation "W" => (fun x => bilinear (Global.val (C.dual K) x))

private def lineAmbient : AmbientLines P K (C.dual K) :=
  C.ambient K (fun s => H.projectiveGauge_differentiable _ s)
    (fun s => H.projectiveGauge_unitary _ s)

theorem affine_pullback (hp : FirstPoint u e C.point) (s : S) (a b : B) :
    sectionForm u W s a b = -H.firstChern s a b :=
  point_pullback u H e (lineAmbient H e C) hp s a b

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)


theorem affine_wedge_degree (hp : FirstPoint u e C.point) (hn : 0 < Module.finrank ℂ B) :
    wedgeDegree Ω hΩ (sectionForm u W) = -wedgeDegree Ω hΩ H.firstChern :=
  point_wedge_degree u H e (lineAmbient H e C) Ω hΩ hp hn

end NonlinearBKNMorphism.Subbundles.Adapted.Gauges
