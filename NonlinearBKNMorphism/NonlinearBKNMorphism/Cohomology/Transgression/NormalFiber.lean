import NonlinearBKNMorphism.Cohomology.Transgression.NormalRegularity
import NonlinearBKNMorphism.Cohomology.Transgression.NormalPoint

/-!
# The fiber energy identities of Theorem 5.32

The normal norms are evaluated relative to base vectors. Only the
individual fibers have to be compact. The vertical Poisson bracket
in the pointwise identity disappears after integration.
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

local instance normalFiberSource : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance normalFiberBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance normalFiberBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance normalFiberFiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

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

variable [MeasurableSpace W] [BorelSpace W]
    [T2Space T]
    {U : S → Type d} [∀ s, TopologicalSpace (U s)] [∀ s, ChartedSpace W (U s)]
    [∀ s, IsManifold 𝓘(ℂ,W) 1 (U s)] [∀ s, CompactSpace (U s)]
    [∀ s, SecondCountableTopology (U s)]
    [∀ s, MeasurableSpace (U s)] [∀ s, BorelSpace (U s)]
    (Z : ∀ s, FiberSlice W (U s) (P.f ∘ F.u) s (pullTwo (B × W) F.u Ω))
    (hol : ∀ s y v, D W (B × W) (Z s).incl y (Complex.I • v) =
      Complex.I • D W (B × W) (Z s).incl y v)

local instance normalFiberFibers (s : S) : IsManifold 𝓘(ℝ,W) ∞ (U s) := Graphs.realBaseSmooth W (U s)

local notation "a₀" => Module.finrank ℂ (B × W)
local notation "n₀" => Module.finrank ℂ B
local notation "k₀" => Module.finrank ℂ W



variable {C : Type u} [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedSpace ℂ C]
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (c : (x : X) → Presentation g R θ θbar x C (L x) (E x) (ι x))
    (corr : Corrected c Ω ζ)


local notation "J₀" => F.jet (θ₀) (A₀) (verticalModel g)
local notation "b₀" => unitaryFrame η hη

/-- Integral of the normal squared norm of the first operator. -/
def fiberPrime (s : S) : ℝ :=
  ∫ y, ∑ i, (((J₀) ((Z s).incl y)).coeff ((b₀) s i)).prime ∂(Z s).measure

/-- Integral of the normal squared norm of the second operator. -/
def fiberDouble (s : S) : ℝ :=
  ∫ y, ∑ i, (((J₀) ((Z s).incl y)).coeff ((b₀) s i)).doublePrime ∂(Z s).measure

variable (K : F.OrthogonalLift Ω)

include ind hΩ H hη K

omit [T2Space T] in
private theorem normal_integrable (s : S) (b : B) :
    Integrable (fun y => (((J₀) ((Z s).incl y)).coeff b).prime) (Z s).measure ∧
    Integrable (fun y => (((J₀) ((Z s).incl y)).coeff b).doublePrime) (Z s).measure := by
  have hG := H.hermitian_of_induces ind hΩ hη (one_pos : (0 : ℝ) < 1)
  have := (Z s).finite
  obtain ⟨hp,hq⟩ := K.continuous_fiber_energies (e := verticalModel g) hη hG hΩ
    (fun x v w => (ind.restricts x v w).trans (fiberHermitian_im P g x v w).symm)
    (bundle_continuousData P R θ θbar hs (Graphs.continuousForm_of_smooth hΩ))
    (p := (Z s).incl) (Z s).smooth.continuous (Z s).projects b
  exact ⟨hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩

include ha law corr

theorem normal_integral_direction (s : S) (b : B) :
    (∫ y, (((J₀) ((Z s).incl y)).coeff b).prime ∂(Z s).measure) -
        (∫ y, (((J₀) ((Z s).incl y)).coeff b).doublePrime ∂(Z s).measure) =
      K.transgression Z ζ s b (Complex.I • b) +
        ∫ y, directionCurvature c (F.u ((Z s).incl y)) b ∂(Z s).measure := by
  have hG := H.hermitian_of_induces ind hΩ hη (one_pos : (0 : ℝ) < 1)
  have hp := normal_integrable (θ := θ) hs ind hΩ H hη Z K s b
  have ht := thetaPair_integral (e := verticalModel g)
    (fun x v w => (ind.restricts x v w).trans (fiberHermitian_im P g x v w).symm)
    (Z s) (closed_slice ind hΩ Z s) (fun _ => fiberHamiltonian_of_comoment hs ha law ind)
    b (Complex.I • b)
  have hk := K.integrable_block hη hG hΩ Z ζ s b (Complex.I • b)
  suffices he : (∫ y, directionCurvature c (F.u ((Z s).incl y)) b ∂(Z s).measure) =
      ((∫ y, (((J₀) ((Z s).incl y)).coeff b).prime ∂(Z s).measure) -
        (∫ y, (((J₀) ((Z s).incl y)).coeff b).doublePrime ∂(Z s).measure)) -
        K.transgression Z ζ s b (Complex.I • b) by rw [he]; abel
  rw [K.transgression_eq hη hG hΩ, ← integral_sub hp.1 hp.2]
  have hz := integral_add hk ht.1
  rw [ht.2,add_zero] at hz
  rw [← hz]
  refine Eq.trans ?_ (integral_sub (hp.1.sub hp.2) (hk.add ht.1))
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only [Pi.sub_apply,Pi.add_apply]
  rw [normal_direction hs ind c corr K]
  abel

/-- The real curvature formula traced in a unitary frame of the base. -/
theorem normal_fiber_identity (s : S) :
    fiberPrime (g := g) (θ := θ) hs hη Z s - fiberDouble (g := g) (θ := θ) hs hη Z s =
      ∑ i, (K.transgression Z ζ s ((b₀) s i) (Complex.I • (b₀) s i) +
        ∫ y, directionCurvature c (F.u ((Z s).incl y)) ((b₀) s i) ∂(Z s).measure) := by
  have hp (i) := normal_integrable (θ := θ) hs ind hΩ H hη Z K s ((b₀) s i)
  rw [fiberPrime,fiberDouble,integral_finsetSum _ (fun i _ => (hp i).1),
    integral_finsetSum _ (fun i _ => (hp i).2), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => normal_integral_direction hs ha law ind hΩ H hη Z c corr K s _

/-- The same identity using the curvature and both pseudocurvatures. -/
theorem normal_fiber_kahler (s : S) :
    fiberPrime (g := g) (θ := θ) hs hη Z s - fiberDouble (g := g) (θ := θ) hs hη Z s =
      ∑ i, (K.transgression Z ζ s ((b₀) s i) (Complex.I • (b₀) s i) +
        ∫ y, let x := F.u ((Z s).incl y)
             let d := ((c x).direction ((b₀) s i)).inModel (verticalModel g x)
             d.μ (diag (d.curvature - d.pseudoPrime - d.pseudoDouble)) ∂(Z s).measure) := by
  rw [normal_fiber_identity hs ha law ind hΩ H hη Z c corr K]
  simp_rw [directionCurvature_eq]

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations

