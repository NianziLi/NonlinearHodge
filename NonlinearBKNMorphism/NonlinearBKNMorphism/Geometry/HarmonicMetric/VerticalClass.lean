import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalDegree
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernMetricChange

/-!
# Metric independence of the vertical class and degree

On the same holomorphic projection cover any two fiber metrics determine
the same de Rham class. On the semi-Kähler base the resulting vertical
tangent degree of every smooth section is therefore metric-independent.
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

open Subfibrations

variable [IsManifold 𝓘(ℂ,B × E) 1 X]
  (g g' : FiberwiseKahlerMetric P)

theorem change_exact :
    ExactTwo ((detAtlas C hC hD g).c₁ - (detAtlas C hC hD g').c₁) :=
  (detAtlas C hC hD g).c₁_metric_exact (detAtlas C hC hD g') rfl rfl

variable [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
  (Ω : TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
  (u : SmoothSection B E P.f)

local instance classBase : IsManifold IB ∞ S := realBaseSmooth B S
local instance classDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

theorem degree_metric (hn : 0 < Module.finrank ℂ B)
    (hd : ClosedPowerOn Ω (Module.finrank ℂ B - 1)) :
    tangentDegree C hC hD g Ω hΩ u = tangentDegree C hC hD g' Ω hΩ u := by
  exact twoDegree_eq_of_exact_sub Ω hΩ hn hd
    (SmoothTwo.pull u.smooth (detAtlas C hC hD g).smooth_c₁)
    (SmoothTwo.pull u.smooth (detAtlas C hC hD g').smooth_c₁)
    ((change_exact C hC hD g g').pull u.smooth)

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
