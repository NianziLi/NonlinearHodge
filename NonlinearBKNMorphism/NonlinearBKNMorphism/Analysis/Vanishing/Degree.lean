import NonlinearBKNMorphism.Analysis.Bochner.Norm
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The degree obstruction for holomorphic sections

The frame describes the base Hermitian metric. Only continuity of the
two scalar densities in this frame is needed. In particular the frame
itself need not be global and smooth. The measure represents ω_S^n.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing

open MeasureTheory NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Bochner
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z} {n : ℕ}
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
  (W : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)
  (fr : S → Module.Basis (Fin n) ℂ B)

/-- Holomorphicity in the differential formulation of Section 2. -/
def HolomorphicSection : Prop := ∀ s v, dbarReal P u H s v = 0

/-- The horizontal trace is a function on the total space. -/
def horizontalTrace (x : X) : ℝ :=
  contraction (fr (P.f x)) (pull (W x) (H.lift x))

theorem horizontalTrace_section (s : S) :
    horizontalTrace (P := P) H W fr (u.map s) =
      contraction (fr s) (horizontalForm u H W s) := by
  unfold horizontalTrace horizontalForm
  rw [u.right]

theorem horizontal_holomorphic (h : IsFlat u H) :
    HolomorphicSection (P := P) u H := by
  intro s v
  simp [dbarReal, h s]

theorem horizontal_iff_zero (hu : HolomorphicSection (P := P) u H) :
    IsFlat u H ↔ ∀ s, partialSq g u H (fr s) s = 0 := by
  constructor
  · intro h s
    apply (partialSq_eq_zero_iff g u H (fr s) s).mpr
    intro v
    simp [partialReal, h s]
  · intro h s
    ext v
    have hv := (partialSq_eq_zero_iff g u H (fr s) s).mp (h s) v
    rw [← derivative_decomposition P u H, hv, hu, add_zero]
    rfl

theorem holomorphic_trace_identity (hW : Induces g H W)
    (hu : HolomorphicSection (P := P) u H) (s : S) :
    contraction (fr s) (sectionForm u W s) =
      partialSq g u H (fr s) s + horizontalTrace (P := P) H W fr (u.map s) := by
  have h := section_pointwise_identity g u H W hW s (fr s)
  rw [contraction_sub, (dbarSq_eq_zero_iff g u H (fr s) s).mpr (hu s), sub_zero] at h
  rw [horizontalTrace_section]
  exact (eq_add_of_sub_eq h.symm)

variable [MeasurableSpace S] [OpensMeasurableSpace S] [CompactSpace S]
  (μ : Measure S) [IsLocallyFiniteMeasure μ]
  (hW : Induces g H W) (hn : 0 < n) (hu : HolomorphicSection (P := P) u H)
  (hp : Continuous (fun s => partialSq g u H (fr s) s))
  (hq : Continuous (fun s => horizontalTrace (P := P) H W fr (u.map s)))

include hW hn hu hp hq in
/-- Equation (energy_id1) of Theorem (degree_obstruction). -/
theorem holomorphic_energy :
    (∫ s, partialSq g u H (fr s) s ∂μ) +
        (∫ s, horizontalTrace (P := P) H W fr (u.map s) ∂μ) =
      (n : ℝ) * degree μ fr (sectionForm u W) := by
  rw [scale_degree μ hn, ← integral_add
    (hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s =>
    (holomorphic_trace_identity g u H W fr hW hu s).symm)

include hW hn hu hp hq in
/-- A lower bound κ on the horizontal trace gives the sharp lower bound
κ vol(S)/n on the degree. It suffices to have the bound on the image. -/
theorem degree_lower_bound {κ : ℝ}
    (hκ : ∀ s, κ ≤ horizontalTrace (P := P) H W fr (u.map s)) :
    κ / n * μ.real Set.univ ≤ degree μ fr (sectionForm u W) := by
  have ha : 0 < (n : ℝ) := by exact_mod_cast hn
  have hi := integral_mono (integrable_const (μ := μ) κ)
    (hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hκ
  have hj : 0 ≤ ∫ s, partialSq g u H (fr s) s ∂μ :=
    integral_nonneg (fun s => partialSq_nonneg g u H _ s)
  rw [integral_const, smul_eq_mul] at hi
  rw [div_mul_eq_mul_div, div_le_iff₀ ha, mul_comm _ (n : ℝ), mul_comm κ]
  rw [← holomorphic_energy g u H W fr μ hW hn hu hp hq]
  exact hi.trans (le_add_of_nonneg_left hj)

include hW hn hu hp hq in
/-- Theorem (degree_obstruction). The equality criterion uses full support,
so it detects pointwise horizontality, including at sets of measure zero. -/
theorem degree_obstruction [μ.IsOpenPosMeasure]
    (hβ : ∀ s, 0 ≤ horizontalTrace (P := P) H W fr (u.map s)) :
    0 ≤ degree μ fr (sectionForm u W) ∧
    (degree μ fr (sectionForm u W) = 0 ↔
      IsFlat u H ∧ Set.range u.map ⊆ (horizontalTrace (P := P) H W fr) ⁻¹' {0}) := by
  refine ⟨by simpa using degree_lower_bound g u H W fr μ hW hn hu hp hq hβ, ?_⟩
  have ha : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he := holomorphic_energy g u H W fr μ hW hn hu hp hq
  rw [← integral_add (hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at he
  have cont : Continuous (fun s => partialSq g u H (fr s) s +
      horizontalTrace (P := P) H W fr (u.map s)) := hp.add hq
  rw [← mul_eq_zero_iff_left ha, ← he, integral_eq_zero_iff_of_nonneg
    (fun s => add_nonneg (partialSq_nonneg g u H _ s) (hβ s))
    ((hp.add hq).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    cont.ae_eq_iff_eq μ continuous_zero,
    horizontal_iff_zero g u H fr hu]
  constructor
  · intro hz
    have h (s : S) := add_eq_zero_iff_of_nonneg (partialSq_nonneg g u H (fr s) s)
      (hβ s) |>.mp (congrFun hz s)
    refine ⟨fun s => (h s).1, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact (h s).2
  · rintro ⟨hf, hβ'⟩
    funext s
    have hz : horizontalTrace (P := P) H W fr (u.map s) = 0 := hβ' ⟨s, rfl⟩
    exact (add_eq_zero_iff_of_nonneg (partialSq_nonneg g u H (fr s) s) (hβ s)).mpr ⟨hf s, hz⟩

end NonlinearBKNMorphism.Vanishing
