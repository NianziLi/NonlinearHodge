import NonlinearBKNMorphism.Analysis.Bochner.InducedMetric

/-!
# Nonlinear BKN and the degree of a holomorphic section

Use the canonical connection of a real (1,1)-form with Kähler fiber
restrictions. Both the quotient operators and the Hermitian norms are
determined by the data. The pointwise statement also applies on a
noncompact base and for a nonintegrable almost complex structure.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open MeasureTheory TopologicalSpace Coupling
open scoped Manifold Topology ContDiff

universe u v w z


open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Vanishing

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  (u : SmoothSection B V P.f)
  (D : QuotientDbar P)
  (ωX : Subfibrations.TwoForm (B × V) X)
  (Ω : Subfibrations.TwoForm B S)
  (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

open Graphs.Hamiltonian SymplecticLift
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

local instance inducingBaseSmooth : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance inducingBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B


local notation "W" => (fun x => bilinear (Global.val ωX x))
local notation "fr" => unitaryFrame Ω hΩ
local notation "n" => Module.finrank ℂ B



namespace InducingForm

variable (hs : Subfibrations.SmoothTwo ωX)
    (ht : Subfibrations.TypeEleven (quotientJ P D) ωX)
    (hk : ∀ s, IsKahlerOnFiber P (verticalForm D hs ht) s)

local notation "g" => restrictedMetric D hs ht hk

/-- The orthogonal Ehresmann connection. -/
def connection : RealConnection B V P.f :=
  (induced hs (restricts_metric D hs ht hk)).exists.choose

local notation "H" => connection D ωX hs ht hk
local notation "A" => RealConnection.quotientPartial P H

theorem induces : Induces g H W :=
  (induced hs (restricts_metric D hs ht hk)).exists.choose_spec

theorem compatible : InducesDbar P H D :=
  (induces D ωX hs ht hk).dbar ht

/-- Theorem 1.1 and Proposition 3.1. -/
theorem pointwise (s : S) :
    partialOpSq g u A (fr s) s - dbarOpSq g u D (fr s) s =
      contraction (fr s) (sectionForm u W s - horizontalForm u H W s) :=
  nonlinearBKN g u H W A D (RealConnection.inducesPartial P H)
    (compatible D ωX hs ht hk) (induces D ωX hs ht hk) s (fr s)

variable [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace S] [BorelSpace S] [CompactSpace S]

local notation "vol" => wedgeVolume Ω hΩ
local notation "q" => horizontalTrace (P := P) H W fr
local notation "deg" => wedgeDegree Ω hΩ (sectionForm u W)

/-- Theorem 1.1 and Corollary 3.3. -/
theorem integrated :
    (∫ s, partialOpSq g u A (fr s) s ∂vol) - (∫ s, dbarOpSq g u D (fr s) s ∂vol) =
      (n : ℝ) * (deg - wedgeDegree Ω hΩ (horizontalForm u H W)) :=
  wedgeBKNEnergyAll g u H ωX Ω hΩ A D (RealConnection.inducesPartial P H)
    (compatible D ωX hs ht hk) (induces D ωX hs ht hk) hs

/-- The trace criterion in every dimension. The energy on the left
uses the quotient (1,0)-operator. -/
theorem degree (hu : ∀ s, dbar P u D s = 0) :
    (∫ s, partialOpSq g u A (fr s) s ∂vol) + (∫ s, q (u.map s) ∂vol) = (n : ℝ) * deg ∧
    ((∀ s, 0 ≤ q (u.map s)) → 0 ≤ deg ∧
      (deg = 0 ↔ IsFlat u H ∧ Set.range u.map ⊆ q ⁻¹' {0})) ∧
    ∀ κ : ℝ, (∀ s, κ ≤ q (u.map s)) → κ / n * (vol).real Set.univ ≤ deg := by
  obtain ⟨hi,hz,hl⟩ := wedge_degree_obstruction_all g u H ωX Ω hΩ D
    (compatible D ωX hs ht hk) (induces D ωX hs ht hk) hs hu
  refine ⟨?_,hz,?_⟩
  · simp only [partialOpSq_eq g u H A (RealConnection.inducesPartial P H)]
    exact hi
  intro κ hκ
  by_cases hn : 0 < n
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [div_mul_eq_mul_div,div_le_iff₀ hn',mul_comm _ (n : ℝ)]
    exact hl κ hκ
  have h0 := Nat.eq_zero_of_not_pos hn
  rw [wedgeDegree_empty h0 Ω hΩ (sectionForm u W),h0,Nat.cast_zero,div_zero,zero_mul]

/-- Theorems 1.2(ii) and 3.12 for a holomorphic section in complex charts. -/
theorem holomorphic_degree [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    (hX : RealizesDbar P D) (hu : MDifferentiable 𝓘(ℂ,B) 𝓘(ℂ,B × V) u.map) :
    (∫ s, partialOpSq g u A (fr s) s ∂vol) + (∫ s, q (u.map s) ∂vol) = (n : ℝ) * deg ∧
    ((∀ x, 0 ≤ q x) → 0 ≤ deg ∧
      (deg = 0 ↔ IsFlat u H ∧ Set.range u.map ⊆ q ⁻¹' {0})) ∧
    ∀ κ : ℝ, (∀ x, κ ≤ q x) → κ / n * (vol).real Set.univ ≤ deg := by
  obtain ⟨hi,hz,hl⟩ := degree u D ωX Ω hΩ hs ht hk
    ((dbar_zero_iff_holomorphic P u D hX).mpr hu)
  exact ⟨hi, fun h => hz (fun s => h (u.map s)),
    fun κ h => hl κ (fun s => h (u.map s))⟩

end InducingForm

end NonlinearBKNMorphism.Bochner
