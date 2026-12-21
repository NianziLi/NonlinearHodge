import NonlinearBKNMorphism.Geometry.Correspondence.ZeroExterior

/-!
# The family correspondence with no lower bound on the source dimension

For a zero-dimensional source the exponent in the closed-power condition
is zero. The degree integral vanishes by the exterior algebra identity on
the empty frame, and the two differential conditions hold on every tangent.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations
open MeasureTheory Graphs Graphs.Hamiltonian Bochner
open Coupling Sections SmoothMorphism Transgression Coupling.Global
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z t d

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
    {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {hs : SmoothConjugateField P θbar}
    {Ω : Subfibrations.TwoForm (B × V) X}
    {ζ : Subfibrations.TwoForm B S}

local instance familiesRealBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance familiesRealDimension : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

namespace HolomorphicLift

/-- Both implications for every smooth lift of a holomorphic map. -/
def AllLiftsAny (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (hs : SmoothConjugateField P θbar)
    (Ω : Subfibrations.TwoForm (B × V) X) (ζ : Subfibrations.TwoForm B S) : Prop :=
  ∀ {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] [FiniteDimensional ℂ D]
    {T : Type t} [TopologicalSpace T] [ChartedSpace D T] [IsManifold 𝓘(ℂ,D) 1 T]
    [T2Space T] [CompactSpace T] [SecondCountableTopology T]
    [MeasurableSpace D] [BorelSpace D] [MeasurableSpace T] [BorelSpace T]
    (q : T → S) (hq : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) q)
    (u : T → X) (hu : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B × V) ∞ u) (hov : P.f ∘ u = q)
    (ωT : Subfibrations.TwoForm D T) (hT : Subfibrations.Hermitian (baseComplex D T) ωT),
    ClosedPowerOn ωT (Module.finrank ℂ D - 1) →
    let F := ofMap (inducedJ P H) q hq u hu hov
    let δ := F.exteriorDegree Ω ζ ωT hT
    let K := shiftedHorizontal P H θ θbar hs
    (F.IsFlat K → δ = 0 ∧ F.IsHiggs (realHiggs P θ)) ∧
    (F.IsHiggs (realHiggs P θ) → 0 ≤ δ ∧ (F.IsFlat K ↔ δ = 0))

theorem allLiftsAny_iff : AllLiftsAny.{u,v,w,z,t,d} H θ hs Ω ζ ↔ AllLifts.{u,v,w,z,t,d} H θ hs Ω ζ := by
  constructor
  · intro h D _ _ _ _ _ T _ _ _ _ _ _ _ _ _ _ q hq u hu hov ωT hT _ hd
    exact h q hq u hu hov ωT hT @hd
  intro h D _ _ _ _ _ T _ _ _ _ _ _ _ _ _ _ q hq u hu hov ωT hT hd
  by_cases hn : 0 < Module.finrank ℂ D
  · exact h q hq u hu hov ωT hT hn @hd
  have hz := Nat.eq_zero_of_not_pos hn
  let F := ofMap (inducedJ P H) q hq u hu hov
  have he := F.empty hz (realHiggs P θ) (shiftedHorizontal P H θ θbar hs)
  have hδ := F.exterior_empty hz Ω ζ ωT hT
  exact ⟨fun _ => ⟨hδ,he.2⟩,fun _ => ⟨le_of_eq hδ.symm,fun _ => hδ,fun _ => he.1⟩⟩

end HolomorphicLift

namespace ImmersedFamily

/-- Both implications for all immersed submersions with semi-Kähler source. -/
def AllSemiKahlerImmersedAny (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (hs : SmoothConjugateField P θbar)
    (Ω : Subfibrations.TwoForm (B × V) X) (ζ : Subfibrations.TwoForm B S) : Prop :=
  ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T] [IsManifold 𝓘(ℂ,B × W) 1 T]
    [T2Space T] [SecondCountableTopology T] [CompactSpace T]
    [MeasurableSpace (B × W)] [BorelSpace (B × W)] [MeasurableSpace T] [BorelSpace T]
    (F : ImmersedFamily (inducedJ P H) (B × W) T)
    (ωT : Subfibrations.TwoForm (B × W) T)
    (hT : Subfibrations.Hermitian (baseComplex (B × W) T) ωT),
    ClosedPowerOn ωT (Module.finrank ℂ (B × W) - 1) →
    let δ := F.exteriorDegree (realHiggs P θ) (shiftedHorizontal P H θ θbar hs)
      (verticalModel g) Ω ζ ωT hT
    let K := shiftedHorizontal P H θ θbar hs
    (F.IsFlat K → δ = 0 ∧ F.IsHiggs (realHiggs P θ)) ∧
    (F.IsHiggs (realHiggs P θ) → 0 ≤ δ ∧ (F.IsFlat K ↔ δ = 0))

theorem allSemiKahlerImmersedAny_iff :
    AllSemiKahlerImmersedAny.{u,v,w,z,t} g H θ hs Ω ζ ↔ AllSemiKahlerImmersed.{u,v,w,z,t} g H θ hs Ω ζ := by
  constructor
  · intro h W _ _ _ _ _ T _ _ _ _ _ _ _ _ _ _ F ωT hT _ hd
    exact h F ωT hT @hd
  intro h W _ _ _ _ _ T _ _ _ _ _ _ _ _ _ _ F ωT hT hd
  by_cases hn : 0 < Module.finrank ℂ (B × W)
  · exact h F ωT hT hn @hd
  have hz := Nat.eq_zero_of_not_pos hn
  let K := shiftedHorizontal P H θ θbar hs
  have he := F.empty hz (realHiggs P θ) K
  have hδ := F.exterior_empty hz (realHiggs P θ) K (verticalModel g) Ω ζ ωT hT
  exact ⟨fun _ => ⟨hδ,he.2⟩,fun _ => ⟨le_of_eq hδ.symm,fun _ => hδ,fun _ => he.1⟩⟩

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations

namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections TopologicalSpace Global MeasureTheory Bochner
open scoped Topology
open scoped Manifold ContDiff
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
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}


open Subfibrations
set_option maxHeartbeats 1000000
namespace UnifiedCharts
local instance allFamilyDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance allFamilyReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

variable (q : UnifiedCharts.{u,v,w,z,j} g H θ θbar F)
    {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g H (fun y => bilinear (Global.val Ω y)))
    (ho : SmoothTwo Ω) (hc : ClosedTwo Ω)
    [ConnectedSpace Y]

include ind ho hc in
/-- Theorem 1.11 with the semi-Kähler hypothesis on each source. -/
theorem familiesAll :
    ∃! η : Subfibrations.TwoForm B S, SmoothTwo η ∧ ClosedTwo η ∧
      Corrected q.presentation Ω η ∧ HolomorphicLift.AllLiftsAny H θ q.conjugate Ω η ∧
        ImmersedFamily.AllSemiKahlerImmersedAny g H θ q.conjugate Ω η := by
  simpa only [HolomorphicLift.allLiftsAny_iff, ImmersedFamily.allSemiKahlerImmersedAny_iff]
    using q.families ind ho hc

/-- For the canonical coupling form every family has zero basic correction. -/
theorem normalized_familiesAll :
    HolomorphicLift.AllLiftsAny H θ q.conjugate q.coupling 0 ∧
      ImmersedFamily.AllSemiKahlerImmersedAny g H θ q.conjugate q.coupling 0 := by
  simpa only [HolomorphicLift.allLiftsAny_iff, ImmersedFamily.allSemiKahlerImmersedAny_iff]
    using q.normalized_families

end UnifiedCharts
end NonlinearBKNMorphism.Graphs.Hamiltonian
