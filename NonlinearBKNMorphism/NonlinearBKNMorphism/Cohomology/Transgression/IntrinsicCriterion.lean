import NonlinearBKNMorphism.Cohomology.Transgression.ImmersedPushforward
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedCriterion
import NonlinearBKNMorphism.Geometry.Subfibrations.PureConnection

/-!
# The intrinsic degree criterion of Theorem 5.32

The split metric at scale one is used only in the proof. Its horizontal
distribution is constructed by a partition of unity. The degree in the
statement is a base integral of the normalized geometric pushforward.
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

local instance intrinsicCriterionSource : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance intrinsicCriterionBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance intrinsicCriterionBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance intrinsicCriterionFiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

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
    [MeasurableSpace T] [BorelSpace T] [T2Space T] [CompactSpace T] [SecondCountableTopology T]
    [MeasurableSpace S] [BorelSpace S]
    {U : S → Type d} [∀ s, TopologicalSpace (U s)] [∀ s, ChartedSpace W (U s)]
    [∀ s, IsManifold 𝓘(ℂ,W) 1 (U s)] [∀ s, CompactSpace (U s)]
    [∀ s, SecondCountableTopology (U s)]
    [∀ s, MeasurableSpace (U s)] [∀ s, BorelSpace (U s)]
    (Z : ∀ s, FiberSlice W (U s) (P.f ∘ F.u) s (pullTwo (B × W) F.u Ω))
    (hol : ∀ s y v, D W (B × W) (Z s).incl y (Complex.I • v) =
      Complex.I • D W (B × W) (Z s).incl y v)

local instance intrinsicCriterionFibers (s : S) : IsManifold 𝓘(ℝ,W) ∞ (U s) := Graphs.realBaseSmooth W (U s)

local notation "a₀" => Module.finrank ℂ (B × W)
local notation "n₀" => Module.finrank ℂ B
local notation "k₀" => Module.finrank ℂ W

variable [CompactSpace S]


variable {C : Type u} [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedSpace ℂ C]
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (c : (x : X) → Presentation g R θ θbar x C (L x) (E x) (ι x))
    (corr : Corrected c Ω ζ) (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs)

include ind ha law hol hζ corr hf hg

/-- A flat family has zero transgressed degree. On a Higgs family
the same degree is nonnegative and detects flatness. -/
theorem intrinsic_degree_criterion (hn : 0 < n₀) :
    (F.IsFlat (A₀) → intrinsicDegree hΩ hη Z ζ = 0) ∧
    (F.IsHiggs (θ₀) → 0 ≤ intrinsicDegree hΩ hη Z ζ ∧
      (F.IsFlat (A₀) ↔ intrinsicDegree hΩ hη Z ζ = 0)) := by
  obtain ⟨J⟩ := F.exists_pureLift hη
  let G := J.splitForm Ω η 1
  have hp : (0:ℝ) < 1 := one_pos
  let hu := J.hermitian_of_induces ind hΩ hη hp
  let b := unitaryFrame G hu
  have hb := unitaryFrame_spec G hu
  let d := factors c hs Ω ζ corr (verticalModel g) ind hf hg
  let r := bundle_continuousData P R θ θbar hs (continuousForm_of_smooth hΩ)
  let gT := baseMetric G hu
  let f := Module.finBasis ℝ (B × W)
  let := gT.locallyFinite f (Module.finrank ℂ (B × W))
  let := gT.openPos f (Module.finrank ℂ (B × W))
  have hnT : 0 < Module.finrank ℂ (B × W) := by
    rw [Module.finrank_prod]
    exact Nat.add_pos_left hn _
  have hd := (F.degree_criterion_of_continuous d b r gT hb
    (gT.volume f (Module.finrank ℂ (B × W))) hnT).2
  have hcomb := combined_intrinsic_degree hs ha law ind hΩ J hη hζ Z hol hn hp
  rw [F.exteriorDegree_eq (θ₀) (A₀) (verticalModel g) Ω ζ _ hu hnT b hb,
    wedgeVolume_eq_metric hu, one_pow, mul_one] at hcomb
  change F.degree b (gT.volume f (Module.finrank ℂ (B × W))) (θ₀) (A₀)
    (verticalModel g) (fun y => bilinear (val Ω y)) (fun s => bilinear (val ζ s)) =
      _ at hcomb
  rw [hcomb] at hd
  have hpos : 0 < ((n₀+k₀-1).choose k₀ : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k₀ ≤ n₀+k₀-1)
  simp only [mul_eq_zero, hpos.ne', false_or] at hd
  exact ⟨hd.1,fun hh => ⟨nonneg_of_mul_nonneg_right (hd.2 hh).1 hpos,(hd.2 hh).2⟩⟩

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations

