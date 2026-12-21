import NonlinearBKNMorphism.Geometry.Subfibrations.CanonicalFiber
import NonlinearBKNMorphism.Geometry.Subfibrations.PureConnection
import NonlinearBKNMorphism.Cohomology.Transgression.ImmersedPushforward

/-!
# Degree of the actual immersed family

Lemmas 5.23 and 5.33 and Remark 5.24. The fiber manifolds, their
volume forms and the complex-linear inclusion derivatives are constructed
from the immersion. The global corrected fiber integral also shows
independence of the chosen pure connection.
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

local instance canonicalSourceSource : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance canonicalSourceBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance canonicalSourceBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance canonicalSourceFiberRank : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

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

local notation "a₀" => Module.finrank ℂ (B × W)
local notation "n₀" => Module.finrank ℂ B
local notation "k₀" => Module.finrank ℂ W

include ha law in
/-- Vanishing of the tangential Higgs contribution for every pure lift. -/
theorem thetaDegree_vanishes (hl : 0 < l) :
    let G := H.splitForm Ω η l
    let hG := H.hermitian_of_induces ind hΩ hη hl
    (∫ x, F.thetaTrace (θ₀) (A₀) (verticalModel g) (unitaryFrame G hG) x / (a₀ : ℝ)
      ∂wedgeVolume G hG) = 0 :=
  thetaDegree_of_comoment hs ha law ind hΩ H hη (F.slice_of_induces ind hΩ)
    (F.slice_of_induces_hol ind hΩ) hl

include ha law hζ in
/-- Independence of the Higgs pair for every positive total dimension. -/
theorem split_degree_independent_of_higgs
    {τ : AlmostHiggsField P} {τbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    (ht : SmoothConjugateField P τbar) (hb : FiberAdapted τ τbar m)
    (hn : 0 < a₀) (hl : 0 < l) :
    let G := H.splitForm Ω η l
    let hG := H.hermitian_of_induces ind hΩ hη hl
    F.exteriorDegree (θ₀) (A₀) (verticalModel g) Ω ζ G hG =
      F.exteriorDegree (realHiggs P τ) (shiftedHorizontal P R τ τbar ht)
        (verticalModel g) Ω ζ G hG :=
  degree_independent_of_higgs hs ha law ind hΩ H hη hζ (F.slice_of_induces ind hΩ)
    (F.slice_of_induces_hol ind hΩ) ht hb hn hl

/-- The intrinsic base degree computed by the corrected pushforward
of the exterior powers, using the orientation of the actual fibers. -/
def canonicalDegree (F : ImmersedFamily (inducedJ P R) (B × W) T)
    (ζ : Subfibrations.TwoForm B S) : ℝ :=
  letI : CompactSpace S := isCompact_univ_iff.mp
    ((Set.range_eq_univ.mpr F.surj) ▸ isCompact_range (P.smooth.comp F.smooth).continuous)
  intrinsicDegree hΩ hη (F.slice_of_induces ind hΩ) ζ

include ha law hζ in
/-- The split degree in terms of the genuine global fiber integral. -/
theorem split_degree (hn : 0 < n₀) (hl : 0 < l) :
    F.exteriorDegree (θ₀) (A₀) (verticalModel g) Ω ζ (H.splitForm Ω η l)
      (H.hermitian_of_induces ind hΩ hη hl) =
      ((n₀+k₀-1).choose k₀ : ℝ) * l ^ (n₀-1) * F.canonicalDegree ind hΩ hη ζ := by
  let : CompactSpace S := isCompact_univ_iff.mp
    ((Set.range_eq_univ.mpr F.surj) ▸ isCompact_range (P.smooth.comp F.smooth).continuous)
  exact combined_intrinsic_degree hs ha law ind hΩ H hη hζ (F.slice_of_induces ind hΩ)
    (F.slice_of_induces_hol ind hΩ) hn hl

include ha law hζ in
/-- At a fixed positive scale one can change both the Higgs pair
and the pure lift, even independently. -/
theorem split_degree_independent
    {τ : AlmostHiggsField P} {τbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    (ht : SmoothConjugateField P τbar) (hb : FiberAdapted τ τbar m)
    (K : F.PureLift) (hn : 0 < n₀) (hl : 0 < l) :
    F.exteriorDegree (θ₀) (A₀) (verticalModel g) Ω ζ (H.splitForm Ω η l)
      (H.hermitian_of_induces ind hΩ hη hl) =
    F.exteriorDegree (realHiggs P τ) (shiftedHorizontal P R τ τbar ht)
      (verticalModel g) Ω ζ (K.splitForm Ω η l) (K.hermitian_of_induces ind hΩ hη hl) :=
  (split_degree hs ha law ind hΩ H hη hζ hn hl).trans
    (split_degree ht hb law ind hΩ K hη hζ hn hl).symm

include ha law hζ in
/-- A single pure lift realizes the comparison at all positive scales. -/
theorem exists_split_degree (F : ImmersedFamily (inducedJ P R) (B × W) T)
    (hn : 0 < n₀) :
    ∃ H : F.PureLift, ∀ l : ℝ, ∀ hl : 0 < l,
      F.exteriorDegree (θ₀) (A₀) (verticalModel g) Ω ζ (H.splitForm Ω η l)
        (H.hermitian_of_induces ind hΩ hη hl) =
        ((n₀+k₀-1).choose k₀ : ℝ) * l ^ (n₀-1) * F.canonicalDegree ind hΩ hη ζ := by
  obtain ⟨H⟩ := F.exists_pureLift hη
  exact ⟨H,fun _ hl => split_degree hs ha law ind hΩ H hη hζ hn hl⟩

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
