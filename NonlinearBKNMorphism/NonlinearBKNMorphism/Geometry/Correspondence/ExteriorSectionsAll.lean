import NonlinearBKNMorphism.Analysis.Bochner.WedgeSections
import NonlinearBKNMorphism.Geometry.Correspondence.ZeroExterior

/-!
# Section energies on a Hermitian base of arbitrary dimension

The lower bound is stated after multiplication by the complex dimension.
For the empty frame the trace, the section degree and both energies vanish.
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
  (g : FiberwiseKahlerMetric P) (u : SmoothSection B V P.f)
  (H : RealConnection B V P.f)
  (ωX : Subfibrations.TwoForm (B × V) X)
  [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
  (Ω : Subfibrations.TwoForm B S)
  (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

open Graphs.Hamiltonian

local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "vol" => wedgeVolume Ω hΩ
local notation "W" => (fun x => bilinear (Global.val ωX x))
local notation "fr" => unitaryFrame Ω hΩ
local notation "n" => Module.finrank ℂ B


omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S] [CompactSpace S] in
/-- Every section over a zero-dimensional base is horizontal. -/
theorem flat_of_empty (hz : n = 0) : IsFlat u H := by
  intro s
  apply LinearMap.ext
  intro a
  rw [empty_vector hz a,map_zero,map_zero]

open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S] [CompactSpace S] in
/-- The complexified base tangent vanishes as well. -/
theorem higgs_of_empty (hz : n = 0) (D : QuotientDbar P) (θ : AlmostHiggsField P) :
    IsHiggsSection P u D θ := by
  let _ : Subsingleton B := ⟨fun x y => (empty_vector hz x).trans (empty_vector hz y).symm⟩
  let _ : Subsingleton (CVec B) := by unfold CVec; infer_instance
  intro s
  apply LinearMap.ext
  intro a
  rw [Subsingleton.elim a 0,map_zero,map_zero]

/-- Corollary 3.3 with the actual exterior products and no frame data. -/
theorem wedgeBKNEnergyAll (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D)
    (hW : Induces g H W) (hc : Subfibrations.SmoothTwo ωX) :
    (∫ s, partialOpSq g u A (fr s) s ∂vol) - (∫ s, dbarOpSq g u D (fr s) s ∂vol) =
      (n : ℝ) * (wedgeDegree Ω hΩ (sectionForm u W) -
        wedgeDegree Ω hΩ (horizontalForm u H W)) := by
  by_cases hn : 0 < n
  · exact wedgeBKNEnergy g u H ωX Ω hΩ hn A D hA hD hW hc
  have hz := Nat.eq_zero_of_not_pos hn
  let _ : IsEmpty (Fin n) := by rw [hz]; infer_instance
  simp only [partialOpSq,dbarOpSq,Finset.sum_of_isEmpty,integral_zero,sub_zero]
  rw [hz,Nat.cast_zero,zero_mul]

/-- Theorem 3.12 with exterior degree and total volume ∫ Ω^n. -/
theorem wedge_degree_obstruction_all (D : QuotientDbar P) (hD : InducesDbar P H D)
    (hW : Induces g H W) (hc : Subfibrations.SmoothTwo ωX)
    (hu : ∀ s, dbar P u D s = 0) :
    (∫ s, partialSq g u H (fr s) s ∂vol) +
        (∫ s, horizontalTrace (P := P) H W fr (u.map s) ∂vol) =
      (n : ℝ) * wedgeDegree Ω hΩ (sectionForm u W) ∧
    ((∀ s, 0 ≤ horizontalTrace (P := P) H W fr (u.map s)) →
      0 ≤ wedgeDegree Ω hΩ (sectionForm u W) ∧
      (wedgeDegree Ω hΩ (sectionForm u W) = 0 ↔
        IsFlat u H ∧ Set.range u.map ⊆ (horizontalTrace (P := P) H W fr) ⁻¹' {0})) ∧
    ∀ κ : ℝ, (∀ s, κ ≤ horizontalTrace (P := P) H W fr (u.map s)) →
      κ * (vol).real Set.univ ≤ (n : ℝ) * wedgeDegree Ω hΩ (sectionForm u W) := by
  by_cases hn : 0 < n
  · obtain ⟨h₁,h₂,h₃⟩ := wedge_degree_obstruction g u H ωX Ω hΩ hn D hD hW hc hu
    refine ⟨h₁,h₂,fun κ hκ => ?_⟩
    have h : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [mul_comm (n : ℝ), ← div_le_iff₀ h, mul_div_right_comm]
    exact h₃ κ hκ
  have hz := Nat.eq_zero_of_not_pos hn
  let _ : IsEmpty (Fin n) := by rw [hz]; infer_instance
  have hq (x : X) : horizontalTrace (P := P) H W fr x = 0 := by
    simp [horizontalTrace, contraction]
  have hδ := wedgeDegree_empty hz Ω hΩ (sectionForm u W)
  refine ⟨?_,fun _ => ⟨le_of_eq hδ.symm, fun _ => ⟨flat_of_empty u H hz,?_⟩, fun _ => hδ⟩,?_⟩
  · simp [partialSq,normSq,hq,hδ]
  · exact fun x _ => hq x
  intro κ hκ
  rw [hδ,mul_zero]
  by_cases he : Nonempty S
  · exact mul_nonpos_of_nonpos_of_nonneg ((hκ he.some).trans_eq (hq _)) measureReal_nonneg
  have h0 : Set.univ = (∅ : Set S) :=
    Set.eq_empty_iff_forall_notMem.mpr (fun s _ => he ⟨s⟩)
  rw [h0]
  simp

end NonlinearBKNMorphism.Bochner
