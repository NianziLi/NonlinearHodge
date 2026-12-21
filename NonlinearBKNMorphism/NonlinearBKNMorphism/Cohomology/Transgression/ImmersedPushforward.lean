import NonlinearBKNMorphism.Geometry.Subfibrations.SplitComoment
import NonlinearBKNMorphism.Cohomology.Transgression.SliceProjection
import NonlinearBKNMorphism.Cohomology.Transgression.FiberOrientation

/-!
# The geometric transgressed degree of an immersed family

Orient the fibers by the form induced by the immersion. The global
pushforward of exterior powers agrees with the integral computed via
any orthogonal lift. This removes the auxiliary lift from the comparison
in Lemma 5.33.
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

local instance immersedPushSource : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance immersedPushBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance immersedPushBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance immersedPushFiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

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

omit [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [IsManifold 𝓘(ℂ,B × W) 1 T] in
/-- The projection of the family has surjective differential. -/
theorem projection_surjective (F : ImmersedFamily (inducedJ P R) (B × W) T) (x : T) :
    Function.Surjective (D (B × W) B (P.f ∘ F.u) x) := by
  intro b
  obtain ⟨v,hv⟩ := F.onto x b
  exact ⟨v,(F.projection x v).symm.trans hv⟩

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace T] [BorelSpace T] [T2Space T] [CompactSpace T] [SecondCountableTopology T]
    [MeasurableSpace S] [BorelSpace S]
    {U : S → Type d} [∀ s, TopologicalSpace (U s)] [∀ s, ChartedSpace W (U s)]
    [∀ s, IsManifold 𝓘(ℂ,W) 1 (U s)] [∀ s, CompactSpace (U s)]
    [∀ s, SecondCountableTopology (U s)]
    [∀ s, MeasurableSpace (U s)] [∀ s, BorelSpace (U s)]
    (Z : ∀ s, FiberSlice W (U s) (P.f ∘ F.u) s (pullTwo (B × W) F.u Ω))
    (hol : ∀ s y v, D W (B × W) (Z s).incl y (Complex.I • v) =
      Complex.I • D W (B × W) (Z s).incl y v)

local instance immersedPushFibers (s : S) : IsManifold 𝓘(ℝ,W) ∞ (U s) := Graphs.realBaseSmooth W (U s)

local notation "a₀" => Module.finrank ℂ (B × W)
local notation "n₀" => Module.finrank ℂ B
local notation "k₀" => Module.finrank ℂ W

variable [CompactSpace S]

/-- The corrected transgression of the pulled-back form, using the complex
orientation of the fibers and no choice of horizontal lift. -/
def intrinsicTransgression (ζ : Subfibrations.TwoForm B S) :=
  FiberAtlas.geometricCorrection (k := Module.finrank ℂ W) (by
    rw [← Module.finrank_mul_finrank ℝ ℂ W, Complex.finrank_real_complex])
    (P.smooth.comp F.smooth) F.projection_surjective (hΩ.pull F.smooth)
    (FiberAtlas.vertical_power_ne (P.smooth.comp F.smooth) F.projection_surjective Z)
    (hΩ.pull F.smooth) ζ

def intrinsicDegree (ζ : Subfibrations.TwoForm B S) :=
  Bochner.twoDegree η hη (intrinsicTransgression hΩ Z ζ)

namespace OrthogonalLift

variable (L : F.OrthogonalLift Ω)

omit [SecondCountableTopology T] [MeasurableSpace S] [BorelSpace S] in
theorem transgression_eq_intrinsic (ζ : Subfibrations.TwoForm B S) (s : S) (b c : B) :
    L.transgression Z ζ s b c = val (intrinsicTransgression hΩ Z ζ) s ![b,c] := by
  have hf := P.smooth.comp F.smooth
  obtain ⟨A⟩ := FiberAtlas.exists_atlas hf F.projection_surjective (hΩ.pull F.smooth)
    (FiberAtlas.vertical_power_ne hf F.projection_surjective Z) (realReference W)
  obtain ⟨x,hx⟩ := F.surj s
  let : Nonempty (U s) := ⟨(Z s).e.symm ⟨x,hx⟩⟩
  unfold intrinsicTransgression
  rw [FiberAtlas.geometricCorrection_eq _ hf F.projection_surjective (hΩ.pull F.smooth)
    (FiberAtlas.vertical_power_ne hf F.projection_surjective Z) (hΩ.pull F.smooth) ζ A]
  symm
  exact A.corrected_eq_slice (Z s) hf L.lift
    (fun x b => (F.projection x _).symm.trans (L.right x b))
    (fun x b v hv => L.orth x b v ((F.projection x v).trans hv)) ζ b c

omit [SecondCountableTopology T] in
theorem transgressedDegree_eq_intrinsic (ζ : Subfibrations.TwoForm B S) :
    L.transgressedDegree hη Z ζ = intrinsicDegree hΩ hη Z ζ := by
  unfold transgressedDegree intrinsicDegree Bochner.twoDegree
  exact congrArg (Bochner.wedgeDegree η hη)
    (funext fun s => funext fun b => funext fun c =>
      L.transgression_eq_intrinsic hΩ Z ζ s b c)

end OrthogonalLift

include ha law hol hζ in
/-- Lemma 5.33 with the true global fiber integral. The split metric
is the metric determined by the pure lift and the positive scale. -/
theorem combined_intrinsic_degree (hn : 0 < n₀) (hl : 0 < l) :
    F.exteriorDegree (θ₀) (A₀) (verticalModel g) Ω ζ (H.splitForm Ω η l)
      (H.hermitian_of_induces ind hΩ hη hl) =
      ((n₀+k₀-1).choose k₀ : ℝ) * l ^ (n₀-1) * intrinsicDegree hΩ hη Z ζ := by
  obtain ⟨L,he⟩ := combined_degree_of_comoment hs ha law ind hΩ H hη hζ Z hol hn hl
  rw [he,L.transgressedDegree_eq_intrinsic hΩ hη Z ζ]

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations

