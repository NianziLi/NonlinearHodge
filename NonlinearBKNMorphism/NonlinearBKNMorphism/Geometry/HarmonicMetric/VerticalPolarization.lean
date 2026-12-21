import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalCover
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernPower

/-!
# Polarizations by powers of the relative anticanonical line

Express the polarizing line in frames supplied by its isomorphism
with a power of the vertical determinant. Its metric can be arbitrary.
A smooth representative of its Chern class then has the predicted
section degree even when a different cover and metric are used for
the vertical tangent.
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
    (hU : K.U = fun i => (C.atPoint i).e.source)
    (hg : ∀ i j x, x ∈ (C.atPoint i).e.source → x ∈ (C.atPoint j).e.source →
      K.g i j x = jacobian C i j x ^ n)

local notation "ρ" => Bochner.Line.Atlas.c₁ (detAtlas C hC hD g)

include hU hg in
theorem polarization_class : ExactTwo (K.c₁ - (n : ℝ) • ρ) :=
  (detAtlas C hC hD g).c₁_power_exact n K hU hg

variable [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
  (Ω : TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
  (u : SmoothSection B E P.f)

local instance polarBase : IsManifold IB ∞ S := realBaseSmooth B S
local instance polarDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

include hC hU hg in
theorem degree_polarization (hn : 0 < Module.finrank ℂ B)
    (hd : ClosedPowerOn Ω (Module.finrank ℂ B - 1))
    (R : BaseCover (dolbeaultJ P D)) (hR : R.toCover.Smooth) (k : FiberwiseKahlerMetric P)
    (ωX : TwoForm (B × E) X) (hs : SmoothTwo ωX) (he : ExactTwo (ωX - K.c₁)) :
    wedgeDegree Ω hΩ (sectionForm u (fun x => bilinear (val ωX x))) =
      (n : ℝ) * tangentDegree R hR hD k Ω hΩ u := by
  have hc : SmoothTwo ((n : ℝ) • (detAtlas C hC hD k).c₁) := fun p U ho hp =>
    ((detAtlas C hC hD k).smooth_c₁ p U ho hp).const_smul (n : ℝ)
  rw [section_degree_eq_twoDegree (P := P) u ωX Ω hΩ,
    twoDegree_eq_of_exact_sub Ω hΩ hn hd (SmoothTwo.pull u.smooth hs)
      (SmoothTwo.pull u.smooth K.smooth_c₁) (he.pull u.smooth),
    twoDegree_eq_of_exact_sub Ω hΩ hn hd (SmoothTwo.pull u.smooth K.smooth_c₁)
      (SmoothTwo.pull u.smooth hc) ((polarization_class C hC hD k n K hU hg).pull u.smooth),
    ← degree_independent C hC hD R hR k Ω hΩ u hn hd k,tangentDegree,
    ← twoDegree_smul Ω hΩ hn]
  rfl

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
