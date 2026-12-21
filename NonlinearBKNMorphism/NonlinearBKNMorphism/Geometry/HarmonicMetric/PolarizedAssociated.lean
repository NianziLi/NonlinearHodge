import NonlinearBKNMorphism.Geometry.HarmonicMetric.PolarizedConnection
import NonlinearBKNMorphism.Geometry.HarmonicMetric.PolarizationIso

/-!
# The polarized degree formula for an associated family

The extension induces the given connection and works for every smooth
section and every choice of metric defining the tangent degree.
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
  (hD : RealizesDbar P D)

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

open Subfibrations Coupling.Global Graphs.Hamiltonian

variable [IsManifold 𝓘(ℂ,B × E) 1 X]
    (g : FiberwiseKahlerMetric P)
    (n : ℕ) (K : Bochner.Line.Atlas (B × E) X)
    (e : Bochner.Line.Atlas.FrameIso K ((detAtlas C hC hD g).tensorPower n))

variable [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
  (Ω : TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

local instance polarizedDegreeBase : IsManifold IB ∞ S := realBaseSmooth B S
local instance polarizedDegreeDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

variable {d : ℕ} {Z : Type*} [TopologicalSpace Z] [ChartedSpace (Coord d) Z]
    [MeasurableSpace Z] [BorelSpace Z] [IsManifold 𝓘(ℂ,Coord d) ∞ Z]
    [T2Space Z] [CompactSpace Z] {κ : Type*} {L : LineAtlas d Z κ} {om : Forms d Z}
    (F : Polarized.Reduction P.f K L om)

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedSpace ℂ T]
    [IsScalarTower ℝ ℂ T] (H : RealConnection B E P.f)

include e in
/-- Example 3.7 for a linearized polarization with reduction frames
preserving the model metric. The form in the polarization class is
constructed and its restriction is part of the conclusion. -/
theorem exists_associated_degree (ho : Kahler om) (hL : InChernClass L om)
    (hu : F.Presented T (fun x b => H.lift x b))
    (hrank : Module.finrank ℝ E = Module.finrank ℝ (Coord d))
    (hn : 0 < Module.finrank ℂ B) (hd : ClosedPowerOn Ω (Module.finrank ℂ B - 1)) :
    ∃ η : TwoForm (B × E) X, SmoothTwo η ∧ ClosedTwo η ∧
      TypeEleven (baseComplex (B × E) X) η ∧ ExactTwo (η - K.c₁) ∧ F.Restricts η ∧
      Polarized.Reduction.Symplectic P.f (fun x b => H.lift x b) η ∧
      ∀ (R : BaseCover (dolbeaultJ P D)) (hR : R.toCover.Smooth) (k : FiberwiseKahlerMetric P)
        (u : SmoothSection B E P.f),
        wedgeDegree Ω hΩ (sectionForm u (fun x => bilinear (val η x))) =
          (n : ℝ) * tangentDegree R hR hD k Ω hΩ u := by
  have hdim : Module.finrank ℝ (B × E) =
      Module.finrank ℝ B + Module.finrank ℝ (Coord d) := by
    rw [Module.finrank_prod,hrank]
  obtain ⟨η,hs,hc,ht,he,hr,hh⟩ := F.exists_symplectic P.smooth ho hL
    (fun x b => H.lift x b) hu H.right hdim
  exact ⟨η,hs,hc,ht,he,hr,hh,fun R hR k u =>
    degree_polarization_iso C hC hD g n K e Ω hΩ u hn hd R hR k η hs he⟩

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
