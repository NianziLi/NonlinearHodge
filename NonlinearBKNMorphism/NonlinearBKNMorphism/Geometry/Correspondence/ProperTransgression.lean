import NonlinearBKNMorphism.Geometry.Correspondence.ProperFiberAtlas
import NonlinearBKNMorphism.Geometry.Correspondence.RealFiberEnergies

/-!
# The global pushforward for a proper immersed projection

Even on a noncompact base the level-set formula gives the same
smooth two-form as fiber integration in oriented charts. Both the
measure on each level set and the atlas on the source are derived.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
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

local instance pushProperSource : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance pushProperBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance pushProperBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance pushProperFiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

open GeometricData

variable {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {m : FiberComoment B V P.f}
    (hs : SmoothConjugateField P θbar)
    (hm : FiberDomain θ θbar m) (he : Equivariant g m)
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

local instance pushProperV : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
local instance pushProperMV : MeasurableSpace V := borel V
local instance pushProperMY : MeasurableSpace Y := borel Y
local instance pushProperBV : BorelSpace V := ⟨rfl⟩
local instance pushProperBY : BorelSpace Y := ⟨rfl⟩

variable (F) (hw : PreservesFiberForm g R) (hp : IsProperMap (P.f ∘ F.u))

local notation "Z₀" => F.slice_of_induces ind hΩ
local notation "b₀" => unitaryFrame η hη
local notation "n₀" => Module.finrank ℂ B
local notation "k₀" => Module.finrank ℂ W
local notation "J₀" => F.jet (θ₀) (A₀) (verticalModel g)

set_option maxHeartbeats 900000



local notation "O₁" => pullTwo (B × W) F.u Ω
local notation "p₀" => P.f ∘ F.u

section
omit [MeasurableSpace S] [BorelSpace S]

include hp ind hΩ hη in
theorem level_atlas : Nonempty (FiberAtlas (p₀) (realReference W) (O₁)) := by
  obtain ⟨H⟩ := F.pureLift_nonempty
  let G := baseMetric _ (H.hermitian_of_induces ind hΩ hη (one_pos : (0 : ℝ) < 1))
  let e := realReference W
  have hf := P.smooth.comp F.smooth
  apply FiberAtlas.of_proper G e hp F.fiberCoordinates hf (hΩ.pull F.smooth)
  intro x L hi hv
  exact FiberAtlas.vertical_power_ne hf F.projection_surjective (Z₀) x _
    (e.linearIndependent.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr hi)) (fun _ => hv _)

omit [BorelSpace B] in
include hp in
theorem level_transgression_eq {e : Module.Basis (Fin (2*k₀)) ℝ W}
    (A : FiberAtlas (p₀) e (O₁)) (s : S) (v w : B) :
    levelTransgression ind hΩ F hη ζ s v w = val (A.corrected (O₁) ζ) s ![v,w] := by
  let : ∀ s, CompactSpace (F.Fiber s) := F.compactFiber hp
  let K := canonicalLift ind hΩ F hη
  exact (A.corrected_eq_slice ((Z₀) s) (P.smooth.comp F.smooth) K.lift
    (fun x b => (F.projection x _).symm.trans (K.right x b))
    (fun x b v hv => K.orth x b v ((F.projection x v).trans hv)) ζ v w).symm

include hp hζ in
theorem level_pushforward :
    ∃! α : Subfibrations.TwoForm B S,
      SmoothTwo α ∧
      (∀ s v w, val α s ![v,w] = levelTransgression ind hΩ F hη ζ s v w) ∧
      (∀ (e : Module.Basis (Fin (2*k₀)) ℝ W) (A : FiberAtlas (p₀) e (O₁)),
        α = A.corrected (O₁) ζ) ∧
      (ClosedTwo ((O₁) - pullTwo (B × W) (p₀) ζ) → ClosedTwo α) := by
  obtain ⟨A⟩ := level_atlas ind hΩ F hη hp
  have hf := P.smooth.comp F.smooth
  have ho : SmoothTwo (O₁) := hΩ.pull F.smooth
  have eq := level_transgression_eq (ζ := ζ) ind hΩ F hη hp A
  refine ⟨A.corrected (O₁) ζ,⟨A.corrected_smooth hf ho hζ,fun s v w => (eq s v w).symm,
    ?_,?_⟩,?_⟩
  · intro e D
    funext s
    apply two_ext (A := B)
    intro v w
    exact (eq s v w).symm.trans (level_transgression_eq ind hΩ F hη hp D s v w)
  · intro hc
    rw [← A.raw_sub_pull hf ho hζ]
    exact A.raw_closed hf (FiberAtlas.smooth_corrected_input hf ho hζ) hc
  · intro α h
    exact h.2.2.1 _ A

variable (corr : BaseCorrection (P := P) R m Ω ζ)

include hp hm he law hζ corr in
theorem proper_prime_real :
    ∃ α : Subfibrations.TwoForm B S, SmoothTwo α ∧
      (∀ (e : Module.Basis (Fin (2*k₀)) ℝ W) (A : FiberAtlas (p₀) e (O₁)),
        α = A.corrected (O₁) ζ) ∧
      ∀ s, fiberPrime (g := g) (θ := θ) hs hη (Z₀) s -
        fiberDouble (g := g) (θ := θ) hs hη (Z₀) s =
      ∑ i, (val α s ![(b₀) s i,Complex.I • (b₀) s i] +
        ∫ y, realMoment R θ θbar m (F.u (F.fiberInclusion s y)) ((b₀) s i)
          ∂((Z₀) s).measure) := by
  obtain ⟨α,⟨ha,eq,hA,_⟩,_⟩ := level_pushforward ind hΩ F hη hζ hp
  refine ⟨α,ha,hA,fun s => ?_⟩
  simp_rw [eq]
  exact level_energy_real hs hm he law ind hΩ F hη corr hp s

include hp hm he law in
theorem proper_prime_identity [ConnectedSpace Y]
    (hc : ClosedTwo Ω) (hd : CurvatureInDomain R m) :
    ∃ ζ α : Subfibrations.TwoForm B S,
      SmoothTwo ζ ∧ BaseCorrection (P := P) R m Ω ζ ∧ SmoothTwo α ∧
      (∀ (e : Module.Basis (Fin (2*k₀)) ℝ W) (A : FiberAtlas (p₀) e (O₁)),
        α = A.corrected (O₁) ζ) ∧
      (∀ s, fiberPrime (g := g) (θ := θ) hs hη (Z₀) s -
        fiberDouble (g := g) (θ := θ) hs hη (Z₀) s =
       ∑ i, (val α s ![(b₀) s i,Complex.I • (b₀) s i] +
        ∫ y, realMoment R θ θbar m (F.u (F.fiberInclusion s y)) ((b₀) s i)
          ∂((Z₀) s).measure)) ∧
      ∀ (q : RelativePair R θ θbar) s,
        fiberPrime (g := g) (θ := θ) hs hη (Z₀) s -
        fiberDouble (g := g) (θ := θ) hs hη (Z₀) s =
       ∑ i, (val α s ![(b₀) s i,Complex.I • (b₀) s i] +
        ∫ y, q.mixedMoment hm he hd (F.u (F.fiberInclusion s y)) ((b₀) s i)
          ∂((Z₀) s).measure) := by
  obtain ⟨ζ,⟨hz,heq⟩,_⟩ := BaseCorrection.existsUnique ind hΩ hc law hd
  obtain ⟨α,ha,hA,h⟩ := proper_prime_real hs hm he law ind hΩ F hη hz hp heq
  refine ⟨ζ,α,hz,heq,ha,hA,h,fun q s => ?_⟩
  simp_rw [RelativePair.mixed_moment]
  exact h s

end
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
