import NonlinearBKNMorphism.Cohomology.Transgression.IntrinsicEnergies
import NonlinearBKNMorphism.Cohomology.Transgression.PureCover
import NonlinearBKNMorphism.Geometry.Subfibrations.CanonicalFiber

/-!
# The degree criterion and normal energies on actual level sets

The pointwise formulas use only properness. Orthogonality determines the
lift and hence its power integral uniquely. In the compact case the
comparison and degree criterion use the global geometric pushforward.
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

local instance canonicalEnergiesSource : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance canonicalEnergiesBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance canonicalEnergiesBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance canonicalEnergiesFiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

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
    {F : ImmersedFamily (inducedJ P R) (B × W) T} (H : F.PureLift) {l : ℝ}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hζ : SmoothTwo ζ)

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace T] [BorelSpace T] [T2Space T] [SecondCountableTopology T]
    [MeasurableSpace S] [BorelSpace S]

variable {C : Type u} [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedSpace ℂ C]
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (c : (x : X) → Presentation g R θ θbar x C (L x) (E x) (ι x))
    (corr : Corrected c Ω ζ)




local notation "Z₀" => F.slice_of_induces ind hΩ
local notation "b₀" => unitaryFrame η hη
local notation "n₀" => Module.finrank ℂ B
local notation "k₀" => Module.finrank ℂ W

variable (F)

def canonicalLift : F.OrthogonalLift Ω :=
  Classical.choice (PureLift.exists_orthogonalLift hη
    ((Classical.choice F.pureLift_nonempty).hermitian_of_induces ind hΩ hη
      (one_pos : (0 : ℝ) < 1)))

/-- The corrected fiber integral on arbitrary, possibly noncompact, bases. -/
def levelTransgression (ζ : Subfibrations.TwoForm B S) :=
  (canonicalLift ind hΩ F hη).transgression (Z₀) ζ

omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S] in
theorem levelTransgression_eq (K : F.OrthogonalLift Ω) :
    levelTransgression ind hΩ F hη ζ = K.transgression (Z₀) ζ := by
  obtain ⟨J⟩ := F.pureLift_nonempty
  have hG := J.hermitian_of_induces ind hΩ hη (one_pos : (0 : ℝ) < 1)
  exact congrArg (fun L : F.OrthogonalLift Ω => L.transgression (Z₀) ζ)
    (OrthogonalLift.unique hη hG (canonicalLift ind hΩ F hη) K)

section Proper

omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]

variable (hp : IsProperMap (P.f ∘ F.u))
include hp ha law corr

theorem proper_energy_real (s : S) :
    fiberPrime (g := g) (θ := θ) hs hη (Z₀) s - fiberDouble (g := g) (θ := θ) hs hη (Z₀) s =
      ∑ i, (levelTransgression ind hΩ F hη ζ s ((b₀) s i) (Complex.I • (b₀) s i) +
        ∫ y, directionCurvature c (F.u (F.fiberInclusion s y)) ((b₀) s i) ∂((Z₀) s).measure) := by
  let : ∀ s, CompactSpace (F.Fiber s) := F.compactFiber hp
  obtain ⟨J⟩ := F.pureLift_nonempty
  exact normal_fiber_identity hs ha law ind hΩ J hη (Z₀) c corr (canonicalLift ind hΩ F hη) s

theorem proper_energy_kahler (s : S) :
    fiberPrime (g := g) (θ := θ) hs hη (Z₀) s - fiberDouble (g := g) (θ := θ) hs hη (Z₀) s =
      ∑ i, (levelTransgression ind hΩ F hη ζ s ((b₀) s i) (Complex.I • (b₀) s i) +
        ∫ y, let x := F.u (F.fiberInclusion s y)
             let d := ((c x).direction ((b₀) s i)).inModel (verticalModel g x)
             d.μ (diag (d.curvature - d.pseudoPrime - d.pseudoDouble)) ∂((Z₀) s).measure) := by
  let : ∀ s, CompactSpace (F.Fiber s) := F.compactFiber hp
  obtain ⟨J⟩ := F.pureLift_nonempty
  exact normal_fiber_kahler hs ha law ind hΩ J hη (Z₀) c corr (canonicalLift ind hΩ F hη) s

end Proper

variable [CompactSpace S] [CompactSpace T]

omit [MeasurableSpace S] [BorelSpace S] in
theorem levelTransgression_global (s : S) (v w : B) :
    levelTransgression ind hΩ F hη ζ s v w =
      val (intrinsicTransgression hΩ (Z₀) ζ) s ![v,w] :=
  (canonicalLift ind hΩ F hη).transgression_eq_intrinsic hΩ (Z₀) ζ s v w

include ha law hζ

theorem canonical_comparison (hn : 0 < n₀) (hl : 0 < l) :
    F.exteriorDegree (θ₀) (A₀) (verticalModel g) Ω ζ (H.splitForm Ω η l)
      (H.hermitian_of_induces ind hΩ hη hl) =
      ((n₀+k₀-1).choose k₀ : ℝ) * l ^ (n₀-1) * intrinsicDegree hΩ hη (Z₀) ζ :=
  combined_intrinsic_degree hs ha law ind hΩ H hη hζ (Z₀)
    (F.slice_of_induces_hol ind hΩ) hn hl

include corr

theorem canonical_criterion (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs) (hn : 0 < n₀) :
    (F.IsFlat (A₀) → intrinsicDegree hΩ hη (Z₀) ζ = 0) ∧
    (F.IsHiggs (θ₀) → 0 ≤ intrinsicDegree hΩ hη (Z₀) ζ ∧
      (F.IsFlat (A₀) ↔ intrinsicDegree hΩ hη (Z₀) ζ = 0)) :=
  intrinsic_degree_criterion hs ha law ind hΩ hη hζ (Z₀)
    (F.slice_of_induces_hol ind hΩ) c corr hf hg hn

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations

