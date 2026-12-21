import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernIso
import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalPolarization

/-!
# The polarized degree comparison for arbitrary holomorphic frames

The only relation between the polarizing line and the vertical tangent
is a holomorphic isomorphism to a power of the relative anticanonical
line. The two atlases may have different domains and metrics.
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

local notation "ρ" => Bochner.Line.Atlas.c₁ (detAtlas C hC hD g)

include e in
theorem polarization_iso_class : ExactTwo (K.c₁ - (n : ℝ) • ρ) := by
  rw [← Bochner.Line.Atlas.c₁_tensorPower]
  exact e.c₁_exact

variable [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
  (Ω : TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
  (u : SmoothSection B E P.f)

local instance isoPolarBase : IsManifold IB ∞ S := realBaseSmooth B S
local instance isoPolarDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

include e in
theorem degree_polarization_iso (hn : 0 < Module.finrank ℂ B)
    (hd : ClosedPowerOn Ω (Module.finrank ℂ B - 1))
    (R : BaseCover (dolbeaultJ P D)) (hR : R.toCover.Smooth) (k : FiberwiseKahlerMetric P)
    (ωX : TwoForm (B × E) X) (hs : SmoothTwo ωX) (he : ExactTwo (ωX - K.c₁)) :
    wedgeDegree Ω hΩ (sectionForm u (fun x => bilinear (val ωX x))) =
      (n : ℝ) * tangentDegree R hR hD k Ω hΩ u := by
  let J := (detAtlas C hC hD g).tensorPower n
  have eq := degree_polarization C hC hD n J rfl (fun _ _ _ _ _ => rfl)
    Ω hΩ u hn hd R hR k K.c₁ K.smooth_c₁ e.c₁_exact
  rw [section_degree_eq_twoDegree (P := P) u K.c₁ Ω hΩ] at eq
  rw [section_degree_eq_twoDegree (P := P) u ωX Ω hΩ,
    twoDegree_eq_of_exact_sub Ω hΩ hn hd (SmoothTwo.pull u.smooth hs)
      (SmoothTwo.pull u.smooth K.smooth_c₁) (he.pull u.smooth)]
  exact eq

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
