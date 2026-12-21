import NonlinearBKNMorphism.Geometry.HarmonicMetric.PolarizedSections

/-! # Example 3.7. The degree for a prescribed relatively cscK form -/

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
local instance relativeFamilyDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

open Polarized.Potential Slices

namespace FiberClass

local notation "F" s => Fiber C hC hD s
local notation "ιF" => inc C hC hD
variable (L : Bochner.Line.Atlas (B × E) X)

open NonlinearBKNMorphism.Polarized.Principal

/-- The form in the revised Example 3.7 is a *single* representative on X.
The scalar curvature test uses the intrinsic determinant metric of its
restriction. Its constant need not be specified in advance. -/
structure RelativeCscK (ωX : TwoForm A X) : Prop where
  smooth : SmoothTwo ωX
  closed : ClosedTwo ωX
  type : TypeEleven (baseComplex A X) ωX
  inClass : ExactTwo (ωX - L.c₁)
  fibers : ∀ s, ∃ h : Subfibrations.Hermitian (baseComplex E (F s)) (pullTwo E (ιF s) ωX),
    ∀ x y, tr (pullTwo E (ιF s) ωX) h (Model.atlas _ h).c₁ x =
      tr (pullTwo E (ιF s) ωX) h (Model.atlas _ h).c₁ y

local instance relativeBaseReal : IsManifold IB ∞ S := realBaseSmooth B S

theorem individual_of_relative {ωX : TwoForm A X} (h : RelativeCscK C hC hD L ωX) :
    IndividualCscK C hC hD L := by
  intro s
  obtain ⟨hF,hsc⟩ := h.fibers s
  exact ⟨_,hF,ClosedTwo.pull (Slices.smooth C hC hD s) h.closed,
    h.inClass.pull (Slices.smooth C hC hD s),hsc⟩

/-- Recover the vertical metric from this very form, without choosing a
second representative or postulating that a family of metrics is smooth. -/
theorem metric_of_relative {ωX : TwoForm A X} (h : RelativeCscK C hC hD L ωX) :
    ∃ g : FiberwiseKahlerMetric P, ∀ (x : X) (a b : verticalSpace B E P.f x),
      val ωX x ![a.val,b.val] = g.omegaRel.form x a b := by
  have hp (x : X) : Positive P ωX x := by
    refine vertical C hC hD (P.f x) ?_ x rfl
    intro y v hv
    obtain ⟨hF,_⟩ := h.fibers (P.f x)
    exact hF.2.2 ⟨y,v⟩ hv
  have eq (x : X) (a : verticalSpace B E P.f x) :
      (P.J x a).val = Complex.I • (show B × E from a.val) :=
    (inducedJ_vertical P D x a).symm.trans (hD x a.val)
  have ht (x : X) (a b : verticalSpace B E P.f x) :
      val ωX x ![(P.J x a).val,(P.J x b).val] = val ωX x ![a.val,b.val] := by
    rw [eq x a,eq x b]
    exact h.type x a.val b.val
  have hpos (x : X) (a : verticalSpace B E P.f x) (ha : a ≠ 0) :
      0 < val ωX x ![a.val,(P.J x a).val] := by
    rw [eq x a]
    exact hp x _ a.property (fun he => ha (Subtype.ext he))
  exact ⟨RestrictedMetric.fiberMetric P ωX h.smooth h.closed ht hpos,fun _ _ _ => rfl⟩

variable [IsManifold 𝓘(ℂ,B × E) 1 X]
  [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
  (Ω : TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

/-- Example 3.7, polarized submersion. The class identity concerns H and
the degree is computed with the given ωX, for every smooth section. The
reference cover and tangent metric in the degree may be chosen independently.
No deformation or automorphism hypothesis is used in this implication. -/
theorem degree_relative_cscK {ωX : TwoForm A X} {q : ℕ} (e : PowerIso C L q)
    (h : RelativeCscK C hC hD L ωX)
    (hn : 0 < Module.finrank ℂ B) (hd : ClosedPowerOn Ω (Module.finrank ℂ B - 1)) :
    (∃ g : FiberwiseKahlerMetric P,
      (∀ (x : X) (a b : verticalSpace B E P.f x),
        val ωX x ![a.val,b.val] = g.omegaRel.form x a b) ∧
      ExactTwo (L.c₁ - (q : ℝ) • (detAtlas C hC hD g).c₁) ∧
      ExactTwo (ωX - (q : ℝ) • (detAtlas C hC hD g).c₁)) ∧
    ∀ (R : BaseCover (dolbeaultJ P D)) (hR : R.toCover.Smooth) (k : FiberwiseKahlerMetric P)
      (u : SmoothSection B E P.f),
      wedgeDegree Ω hΩ (sectionForm u (fun x => bilinear (val ωX x))) =
        (q : ℝ) * tangentDegree R hR hD k Ω hΩ u := by
  obtain ⟨g,hg⟩ := metric_of_relative C hC hD L h
  have hc := polarization_iso_class C hC hD g q L (frame C hC hD L e g)
  refine ⟨⟨g,hg,hc,?_⟩,any_representative C hC hD L Ω hΩ e hn hd ωX h.smooth h.inClass⟩
  let T := (q : ℝ) • (detAtlas C hC hD g).c₁
  have hn' : T - L.c₁ = (-1 : ℝ) • (L.c₁ - T) := by
    funext y
    apply ContinuousAlternatingMap.ext
    intro v
    change val T y v - val L.c₁ y v = (-1 : ℝ) * (val L.c₁ y v - val T y v)
    ring
  have hrev : ExactTwo (T - L.c₁) := by
    rw [hn']
    exact hc.smul (-1)
  have hdif := h.inClass.sub hrev
  rw [sub_sub_sub_cancel_right] at hdif
  exact hdif

end FiberClass
end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
