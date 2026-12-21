import NonlinearBKNMorphism.Geometry.HarmonicMetric.PositiveGluing
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ModelAtlas

/-!
# Positive representatives and section degrees without a smooth cscK family

The isomorphism with a power of the relative anticanonical line uses
only its Jacobian transitions. In the degree identity the representative
may be any smooth form of the specified class. A different assertion
constructs a relatively positive representative from existence of a
Kähler form on each fiber. The latter representative need not be cscK.
-/

noncomputable section
open Filter TopologicalSpace Set
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

variable {B E X S Y : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {D : QuotientDbar P}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner

namespace VerticalDet

variable (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)
  (hD : RealizesDbar P D)

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

open Subfibrations Coupling.Global
open Graphs.Hamiltonian MetricChart
local notation "A" => B × E
local instance sectionFamilyDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

open Polarized.Potential Slices

variable [IsManifold 𝓘(ℂ,B × E) 1 X]


namespace FiberClass

local notation "F" s => Fiber C hC hD s
local notation "ιF" => inc C hC hD
local notation "δ" => Coupling.Global.D
variable (L : Bochner.Line.Atlas (B × E) X)


open NonlinearBKNMorphism.Polarized.Principal

/-- A holomorphic isomorphism with the anticanonical power written
without selecting a vertical metric. -/
structure PowerIso (n : ℕ) where
  u : X → X → X → ℂ
  regular : ∀ i j x, x ∈ (C.atPoint i).e.source → x ∈ L.U j →
    Bochner.Line.Regular (B := B × E) (u i j) x
  ne : ∀ i j x, x ∈ (C.atPoint i).e.source → x ∈ L.U j → u i j x ≠ 0
  left : ∀ i j k x, x ∈ (C.atPoint i).e.source → x ∈ (C.atPoint j).e.source → x ∈ L.U k →
    jacobian C i j x ^ n * u j k x = u i k x
  right : ∀ i j k x, x ∈ (C.atPoint i).e.source → x ∈ L.U j → x ∈ L.U k →
    u i j x * L.g j k x = u i k x

variable {n : ℕ}
def frame (e : PowerIso C L n) (g : FiberwiseKahlerMetric P) :
    Bochner.Line.Atlas.FrameIso L ((detAtlas C hC hD g).tensorPower n) where
  u := e.u
  regular := e.regular
  ne := e.ne
  left := e.left
  right := e.right

def ofFrame (g : FiberwiseKahlerMetric P)
    (e : Bochner.Line.Atlas.FrameIso L ((detAtlas C hC hD g).tensorPower n)) :
    PowerIso C L n where
  u := e.u
  regular := e.regular
  ne := e.ne
  left := e.left
  right := e.right

/-- Existence on individual fibers. The representative and its scalar
curvature constant may both depend on s without any joint regularity. -/
def IndividualCscK : Prop :=
  ∀ s, ∃ (ωs : TwoForm E (F s))
      (hω : Subfibrations.Hermitian (baseComplex E (F s)) ωs),
    ClosedTwo ωs ∧ ExactTwo (ωs - pullTwo E (ιF s) L.c₁) ∧
      ∀ x y, tr ωs hω (Model.atlas ωs hω).c₁ x = tr ωs hω (Model.atlas ωs hω).c₁ y

omit [IsManifold IM 1 X] in
theorem polarized_of_individual (h : IndividualCscK C hC hD L) :
    Polarized C hC hD L := by
  intro s
  obtain ⟨ωs,hs,hc,he,_⟩ := h s
  exact ⟨ωs,hs,hc,he⟩

variable [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
  (Ω : TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
local instance sectionFamilyReal : IsManifold IB ∞ S := realBaseSmooth B S

include hC in
/-- The degree comparison uses no positivity, closedness or scalar
curvature hypothesis on the smooth representative beyond its class. -/
theorem any_representative (e : PowerIso C L n)
    (hn : 0 < Module.finrank ℂ B) (hd : ClosedPowerOn Ω (Module.finrank ℂ B - 1))
    (ωX : TwoForm A X) (hs : SmoothTwo ωX) (he : ExactTwo (ωX - L.c₁))
    (R : BaseCover (dolbeaultJ P D)) (hR : R.toCover.Smooth) (k : FiberwiseKahlerMetric P)
    (u : SmoothSection B E P.f) :
    wedgeDegree Ω hΩ (sectionForm u (fun x => bilinear (val ωX x))) =
      (n : ℝ) * tangentDegree R hR hD k Ω hΩ u :=
  degree_polarization_iso C hC hD k n L (frame C hC hD L e k) Ω hΩ u hn hd R hR k ωX hs he

/-- Companion to Example 3.7 under individual fiberwise existence alone.
No choice of a smoothly varying family of cscK forms occurs in the input. -/
theorem degree_from_individual [CompactSpace Y] (e : PowerIso C L n)
    (h : IndividualCscK C hC hD L)
    (hn : 0 < Module.finrank ℂ B) (hd : ClosedPowerOn Ω (Module.finrank ℂ B - 1)) :
    ∃ (ωX : TwoForm A X) (g : FiberwiseKahlerMetric P),
      SmoothTwo ωX ∧ ClosedTwo ωX ∧ TypeEleven (baseComplex A X) ωX ∧
      ExactTwo (ωX - L.c₁) ∧ (∀ x, Positive P ωX x) ∧
      (∀ (x : X) (a b : verticalSpace B E P.f x),
        val ωX x ![a.val,b.val] = g.omegaRel.form x a b) ∧
      ExactTwo (L.c₁ - (n : ℝ) • (detAtlas C hC hD g).c₁) ∧
      ∀ (R : BaseCover (dolbeaultJ P D)) (hR : R.toCover.Smooth) (k : FiberwiseKahlerMetric P)
        (u : SmoothSection B E P.f),
        wedgeDegree Ω hΩ (sectionForm u (fun x => bilinear (val ωX x))) =
          (n : ℝ) * tangentDegree R hR hD k Ω hΩ u := by
  obtain ⟨ωX,g,hs,hc,ht,he,hp,hg⟩ :=
    relative_positive C hC hD L (polarized_of_individual C hC hD L h)
  exact ⟨ωX,g,hs,hc,ht,he,hp,hg,
    polarization_iso_class C hC hD g n L (frame C hC hD L e g),
    any_representative C hC hD L Ω hΩ e hn hd ωX hs he⟩

end FiberClass
end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
