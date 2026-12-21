import NonlinearBKNMorphism.Cohomology.Transgression.NormalFiber
import NonlinearBKNMorphism.Cohomology.Transgression.IntrinsicCriterion

/-!
# Energy identities using the global geometric pushforward

On a compact source, the form in both identities is independent
of local charts, partitions and lifts.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T] [IsManifold 𝓘(ℂ,B × W) 1 T]

namespace ImmersedFamily
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open Coupling.Global MeasureTheory MetricTensor

local instance intrinsicEnergiesSource : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance intrinsicEnergiesBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance intrinsicEnergiesBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance intrinsicEnergiesFiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

open GeometricData

variable {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {m : FiberComoment B V P.f}
    (hs : SmoothConjugateField P θbar)
    (ha : FiberAdapted θ θbar m)
    (law : RelativeLaw g m)
    {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g R (fun x => bilinear (val Ω x)))
    (hΩ : SmoothTwo Ω)

local notation "I₀" => inducedJ P R
local notation "θ₀" => realHiggs P θ
local notation "A₀" => shiftedHorizontal P R θ θbar hs

variable {η ζ : Subfibrations.TwoForm B S}
    {F : ImmersedFamily (inducedJ P R) (B × W) T}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hζ : SmoothTwo ζ)

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace T] [BorelSpace T] [T2Space T] [CompactSpace T]
    [MeasurableSpace S] [BorelSpace S]
    {U : S → Type d} [∀ s, TopologicalSpace (U s)] [∀ s, ChartedSpace W (U s)]
    [∀ s, IsManifold 𝓘(ℂ,W) 1 (U s)] [∀ s, CompactSpace (U s)]
    [∀ s, SecondCountableTopology (U s)]
    [∀ s, MeasurableSpace (U s)] [∀ s, BorelSpace (U s)]
    (Z : ∀ s, FiberSlice W (U s) (P.f ∘ F.u) s (pullTwo (B × W) F.u Ω))
    (hol : ∀ s y v, D W (B × W) (Z s).incl y (Complex.I • v) =
      Complex.I • D W (B × W) (Z s).incl y v)

local instance intrinsicEnergiesFibers (s : S) : IsManifold 𝓘(ℝ,W) ∞ (U s) := Graphs.realBaseSmooth W (U s)

local notation "a₀" => Module.finrank ℂ (B × W)
local notation "n₀" => Module.finrank ℂ B
local notation "k₀" => Module.finrank ℂ W

variable [CompactSpace S]


variable {C : Type u} [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedSpace ℂ C]
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (c : (x : X) → Presentation g R θ θbar x C (L x) (E x) (ι x))
    (corr : Corrected c Ω ζ)



local notation "b₀" => unitaryFrame η hη

include ind ha law corr

/-- The real curvature formula traced in a unitary frame of the base. -/
theorem intrinsic_energy_identity (s : S) :
    fiberPrime (g := g) (θ := θ) hs hη Z s - fiberDouble (g := g) (θ := θ) hs hη Z s =
      ∑ i, (val (intrinsicTransgression hΩ Z ζ) s ![(b₀) s i,Complex.I • (b₀) s i] +
        ∫ y, directionCurvature c (F.u ((Z s).incl y)) ((b₀) s i) ∂(Z s).measure) := by
  obtain ⟨H⟩ := F.exists_pureLift hη
  have hG := H.hermitian_of_induces ind hΩ hη (one_pos : (0 : ℝ) < 1)
  obtain ⟨K⟩ := PureLift.exists_orthogonalLift hη hG
  rw [normal_fiber_identity hs ha law ind hΩ H hη Z c corr K]
  simp_rw [K.transgression_eq_intrinsic hΩ Z ζ]

/-- The same identity using the curvature and both pseudocurvatures. -/
theorem intrinsic_energy_kahler (s : S) :
    fiberPrime (g := g) (θ := θ) hs hη Z s - fiberDouble (g := g) (θ := θ) hs hη Z s =
      ∑ i, (val (intrinsicTransgression hΩ Z ζ) s ![(b₀) s i,Complex.I • (b₀) s i] +
        ∫ y, let x := F.u ((Z s).incl y)
             let d := ((c x).direction ((b₀) s i)).inModel (verticalModel g x)
             d.μ (diag (d.curvature - d.pseudoPrime - d.pseudoDouble)) ∂(Z s).measure) := by
  rw [intrinsic_energy_identity hs ha law ind hΩ hη Z c corr]
  simp_rw [directionCurvature_eq]

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations

