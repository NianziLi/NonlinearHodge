import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalRicci
import NonlinearBKNMorphism.Cohomology.Sections.ExactDegree
import NonlinearBKNMorphism.Cohomology.Transgression.ClassOperations

/-!
# Vertical tangent degree in Example 3.7

We use the exterior degree of the pullback of the determinant Chern
form, including for a smooth section which is not holomorphic. The
Kähler–Einstein specialization uses the fiber Ricci equation to verify
the restriction of the normalized ambient form.
-/

noncomputable section
open Filter TopologicalSpace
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

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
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
  (hD : RealizesDbar P D) (i j k : X) {x : X}

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

open Subfibrations Coupling.Global Graphs.Hamiltonian MeasureTheory

variable [IsManifold 𝓘(ℂ,B × E) 1 X]
  (g : FiberwiseKahlerMetric P) (l : ℝ)

local notation "ρ" => Bochner.Line.Atlas.c₁ (detAtlas C hC hD g)

/-- The normalized Chern form λ⁻¹ρ_{X/S}. -/
def normalized : TwoForm (B × E) X := l⁻¹ • ρ

local notation "ω₀" => normalized C hC hD g l

theorem normalized_smooth : SmoothTwo ω₀ :=
  fun p U ho hp => ((detAtlas C hC hD g).smooth_c₁ p U ho hp).const_smul l⁻¹

theorem normalized_closed : ClosedTwo ω₀ :=
  closed_smul (detAtlas C hC hD g).closed_c₁ _

theorem normalized_type : TypeEleven (baseComplex (B × E) X) ω₀ :=
  fun x v w => congrArg (l⁻¹ * ·) ((detAtlas C hC hD g).type_c₁ x v w)

/-- Under the fiber Einstein equation this is a relative Kähler form
extending the specified fiberwise form. -/
theorem normalized_vertical (hl : 0 < l) (h : Einstein C hC g l)
    (x : X) (a b : verticalSpace B E P.f x) :
    (ω₀) x ![a.val,b.val] = g.omegaRel.form x a b := by
  change l⁻¹ * ρ x ![a.val,b.val] = _
  rw [chern_restricts C hC hD g h,inv_mul_cancel_left₀ hl.ne']

/-- The horizontal condition is separate from the restriction of the
form to the fibers. -/
theorem induces (hl : 0 < l) (h : Einstein C hC g l) (H : RealConnection B E P.f)
    (ho : ∀ (x : X) (v : B) (b : verticalSpace B E P.f x),
      ρ x ![H.lift x v,b.val] = 0) :
    Induces g H (fun x => bilinear (val ω₀ x)) where
  alternating x a := (val ω₀ x).map_eq_zero_of_eq ![a,a] (i := 0) (j := 1) rfl (by decide)
  restricts := normalized_vertical C hC hD g l hl h
  orthogonal x v b := by
    change l⁻¹ * ρ x ![H.lift x v,b.val] = 0
    rw [ho,mul_zero]

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    (Ω : TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (u : SmoothSection B E P.f)

local instance degreeBase : IsManifold IB ∞ S := realBaseSmooth B S
local instance degreeDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

/-- The exterior degree ∫ u* c₁(det T_{X/S}) ∧ Ω^(n−1). -/
def tangentDegree : ℝ := twoDegree Ω hΩ (pullTwo B u.map ρ)

local notation "δ" => tangentDegree C hC hD g Ω hΩ u
local notation "nB" => Module.finrank ℂ B
local notation "μ" => MetricTensor.volume (baseMetric Ω hΩ) (Module.finBasis ℝ B) nB

/-- Any pointwise unitary frame computes the same degree. -/
theorem degree_frame (hn : 0 < nB)
    {fr : S → Module.Basis (Fin nB) ℂ B} (hf : Unitary Ω fr) :
    degree μ fr (sectionForm u (fun x => bilinear (val ρ x))) = δ := by
  rw [tangentDegree, ← section_degree_eq_twoDegree (P := P) u ρ Ω hΩ,
    wedgeDegree_eq_degree hΩ hn]
  unfold degree
  apply integral_congr_ae
  filter_upwards with s
  let A := bilinear (val (pullTwo B u.map ρ) s)
  have ha : A.IsAlt := fun a =>
    (val (pullTwo B u.map ρ) s).map_eq_zero_of_eq ![a,a] (i := 0) (j := 1) rfl (by decide)
  have he : sectionForm u (fun x => bilinear (val ρ x)) s = fun a b => A a b := by
    funext a b
    exact (val_pull u.map ρ s a b).symm
  rw [he,unitary_contraction hΩ hf (unitaryFrame_spec Ω hΩ) s A ha]

/-- For the normalized Chern form the equality of degrees holds on
every Hermitian base, without a closedness hypothesis on Ω^(n−1). -/
theorem degree_normalized (hn : 0 < nB) :
    wedgeDegree Ω hΩ (sectionForm u (fun x => bilinear (val ω₀ x))) = l⁻¹ * δ := by
  rw [section_degree_eq_twoDegree (P := P) u ω₀ Ω hΩ, tangentDegree,
    ← twoDegree_smul Ω hΩ hn]
  rfl

variable [CompactSpace S]

/-- Comparison in cohomology with an arbitrary ambient two-form. The
Chern term here is built from the relative metric and vertical Jacobians. -/
theorem degree_comparison (hn : 0 < nB) (hd : ClosedPowerOn Ω (nB - 1))
    (ωX : TwoForm (B × E) X) (η : TwoForm B S) (c : ℝ)
    (hs : SmoothTwo ωX) (hη : SmoothTwo η)
    (he : ExactTwo (ωX - (c • ρ + pullTwo (B × E) P.f η))) :
    wedgeDegree Ω hΩ (sectionForm u (fun x => bilinear (val ωX x))) =
      c * δ + twoDegree Ω hΩ η := by
  rw [section_degree_vertical_class (P := P) u ωX Ω hΩ hn hd ρ η c hs
    (detAtlas C hC hD g).smooth_c₁ hη he, section_degree_eq_twoDegree (P := P) u ρ Ω hΩ]
  rfl

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
