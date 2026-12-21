import NonlinearBKNMorphism.Geometry.Correspondence.Fano
import NonlinearBKNMorphism.Geometry.Sections.TotalConnection
import NonlinearBKNMorphism.Analysis.Integration.Vanishing

/-!
# The section correspondence with the total connection constructed

In both criteria the horizontal lift is computed from the original
connection and the two Higgs fields. The two splitting equations follow
from this construction. Positivity on open sets follows from the volume
atlas used for Stokes' theorem. Only the corrected degree density is
assumed continuous.
-/

noncomputable section

namespace NonlinearBKNMorphism

open MeasureTheory Bochner Coupling Transgression
open scoped Manifold Topology

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    {μ : Measure S} {ν : Measure B} {n : ℕ} {A : VolumeAtlas μ ν} {g : Balanced A n}


variable {E L : S → Type*}
    [∀ s, NormedAddCommGroup (E s)] [∀ s, InnerProductSpace ℂ (E s)]
    [∀ s, LieRing (L s)] [∀ s, LieAlgebra ℂ (L s)] [∀ s, Module ℝ (L s)]
    (C : (s : S) → Fin n → Components (E s)) (d : (s : S) → Fin n → Direction (E s) (L s))


/-- The Hamiltonian line identities give a chartwise divergence. -/
theorem alpha_divergence (a : Primitive g) (h : RealizesAlpha C d a) :
    A.HasDivergence a.V (Frame.divergence C d) := by
  refine ⟨a.regular, fun i s hs => ?_⟩
  rw [a.div_eq i s hs]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact congrArg₂ (· - ·)
    ((h.x i s hs r).derivative.unique (a.line_derivative i s hs _ _))
    ((h.y i s hs r).derivative.unique (a.line_derivative i s hs _ _))

variable [BorelSpace B] [FiniteDimensional ℝ B] [Measure.IsAddHaarMeasure ν]
    [OpensMeasurableSpace S]

/-- Theorem 4.17. Flatness makes the divergence nonpositive. Its vanishing
can be checked in each volume chart, without continuity of frame norms. -/
theorem Frame.flat_higgs_of_primitive (h : Frame.Compatible C d)
    (a : Primitive g) (hα : RealizesAlpha C d a) (hf : Frame.Flat C) : Frame.Higgs C := by
  have eq (s : S) : 4 * Frame.doublePrime C s = -2 * Frame.divergence C d s := by
    have z := Frame.harmonic_anomaly C (fun _ => ⊥) d h s
    rw [Frame.normal_bot, Frame.anomaly_bot, Pi.zero_apply, sub_zero, Frame.flat_conjugate C hf] at z
    exact z
  have hz := (alpha_divergence C d a hα).vanish (fun s => by
    have nn : 0 ≤ Frame.doublePrime C s := Finset.sum_nonneg fun i _ =>
      show 0 ≤ (C s i).doublePrime from add_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith only [nn, eq s])
  exact (Frame.double_zero_iff C).mp (fun s => by linarith only [hz s, eq s])

end NonlinearBKNMorphism

namespace NonlinearBKNMorphism.Bochner
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open MeasureTheory NonlinearBKNMorphism.Sections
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

open Coupling

variable (A : AlmostConnection P) (D : QuotientDbar P)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    {E L : S → Type*} [∀ s, NormedAddCommGroup (E s)] [∀ s, InnerProductSpace ℂ (E s)]
    [∀ s, LieRing (L s)] [∀ s, LieAlgebra ℂ (L s)] [∀ s, Module ℝ (L s)]
    (fr : S → Module.Basis (Fin n) ℂ B) (e : (s : S) → P.T10 (u.map s) ≃ₗ[ℂ] E s)
    (d : (s : S) → Fin n → Direction (E s) (L s))

local notation "C₀" => sectionComponents P u A D θ θbar fr e

variable [MeasurableSpace S] [OpensMeasurableSpace S] [CompactSpace S]
    (μ : Measure S) [IsFiniteMeasureOnCompacts μ]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    (ν : Measure B) [Measure.IsAddHaarMeasure ν]

/-- Corollary 4.19. The connection used to test flatness is the
unique real connection lifting the two shifted splittings. -/
theorem section_hodge_total (ζ : S → B → B → ℝ)
    (hs : SmoothConjugateField P θbar)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) (hW : Induces g H W)
    (hn : 0 < n) (unitary : ∀ s v, ‖e s v‖ ^ 2 = verticalNormSq g (u.map s) v)
    (h : Frame.Compatible C₀ d) (flat : ∀ s i, (d s i).curvature = 0)
    (coupling : ∀ s i, horizontalForm u H W s (fr s i) (Complex.I • fr s i) =
      -(d s i).μ (diag ⁅(d s i).A, (d s i).B⁆) + ζ s (fr s i) (Complex.I • fr s i))
    (hρ : Continuous (fun s => contraction (fr s) (sectionForm u W s - ζ s)))
    {atlas : VolumeAtlas μ ν} {balanced : Balanced atlas n}
    (α : Primitive balanced) (hα : RealizesAlpha C₀ d α) :
    IsFlat u (totalConnection P H θ θbar hs) ↔ IsHiggsSection P u D θ ∧ degree μ fr (sectionForm u W - ζ) = 0 := by
  let _ := atlas.openPos
  rw [flat_iff_frame P u A D θ θbar fr e (totalConnection_spec P H A D θ θbar hs hA hD),
    higgs_iff_frame P u A D θ θbar fr e]
  have k (hg : Frame.Higgs C₀) : Frame.Flat C₀ ↔ degree μ fr (sectionForm u W - ζ) = 0 := by
    have hz : Frame.doublePrime C₀ = 0 := funext ((Frame.double_zero_iff C₀).mpr hg)
    have hp : Continuous (Frame.prime C₀) := by
      refine hρ.congr fun s => ?_
      simpa only [hz, Pi.zero_apply, sub_zero] using
        (section_kahler g u H W A D θ θbar fr e d ζ hA hD hW unitary h flat coupling s).symm
    have hq : Continuous (Frame.doublePrime C₀) := by rw [hz]; exact continuous_const
    have eq : (∫ s, Frame.prime C₀ s ∂μ) - (∫ s, Frame.doublePrime C₀ s ∂μ) =
        (n : ℝ) * degree μ fr (sectionForm u W - ζ) :=
      Frame.integrate_degree μ C₀ hn _ hp hq
        (section_kahler g u H W A D θ θbar fr e d ζ hA hD hW unitary h flat coupling)
    exact ((Frame.degree_criterion hn hp eq).2 hg).2
  constructor
  · intro hf
    have hg := Frame.flat_higgs_of_primitive C₀ d h α hα hf
    exact ⟨hg, (k hg).mp hf⟩
  · exact fun ⟨hg, hz⟩ => (k hg).mpr hz

/-- The vertical Chern–Weil degree criterion of Theorem 1.5 with the
chosen representative ρ and the normalized fiber form ρ/l. -/
theorem fano_section_total (ρ : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)
    (l : ℝ) (hl : 0 < l) (hs : SmoothConjugateField P θbar)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) (hW : Induces g H (fun x => l⁻¹ • ρ x))
    (hn : 0 < n) (unitary : ∀ s v, ‖e s v‖ ^ 2 = verticalNormSq g (u.map s) v)
    (h : Frame.Compatible C₀ d) (flat : ∀ s i, (d s i).curvature = 0)
    (coupling : ∀ s i, horizontalForm u H (fun x => l⁻¹ • ρ x) s (fr s i) (Complex.I • fr s i) =
      -(d s i).μ (diag ⁅(d s i).A, (d s i).B⁆))
    (hρ : Continuous (fun s => contraction (fr s) (sectionForm u (fun x => l⁻¹ • ρ x) s)))
    {atlas : VolumeAtlas μ ν} {balanced : Balanced atlas n}
    (α : Primitive balanced) (hα : RealizesAlpha C₀ d α) :
    IsFlat u (totalConnection P H θ θbar hs) ↔ IsHiggsSection P u D θ ∧ degree μ fr (sectionForm u ρ) = 0 := by
  have hh := section_hodge_total g u H (fun x => l⁻¹ • ρ x) A D θ θbar fr e d μ ν 0
    hs hA hD hW hn unitary h flat (by simpa using coupling) (by simpa using hρ) α hα
  rw [sub_zero, degree_ke_vertical_tangent, mul_eq_zero] at hh
  simpa only [inv_ne_zero hl.ne', false_or] using hh

end NonlinearBKNMorphism.Bochner
