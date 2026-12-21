import NonlinearBKNMorphism.Cohomology.Transgression.GlobalPushforward
import NonlinearBKNMorphism.Cohomology.Transgression.FiberScaling
import NonlinearBKNMorphism.Cohomology.Transgression.ChartDescent
import NonlinearBKNMorphism.Cohomology.Sections.TwoFormDegree

/-!
# The transgression and its exterior degree

The normalized fiber integral is a smooth real two-form. The projection
formula proves smoothness of the correction and compactness of the base
provides integrability of its exterior degree.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.FiberAtlas

open MeasureTheory Set Filter Coupling.Global SubmersionAtlas
open scoped Topology ContDiff Manifold

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]
    [MeasurableSpace B] [MeasurableSpace V] [BorelSpace V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [MeasurableSpace X]
    [TopologicalSpace S] [ChartedSpace B S] {k l : ℕ}
    {f : X → S} {O : Subfibrations.TwoForm (B × V) X}
    {e : Module.Basis (Fin (2*k)) ℝ V}
    (A : FiberAtlas f e O)

variable {α : Subfibrations.TwoForm (B × V) X} {ζ : Subfibrations.TwoForm B S}

theorem plot_raw (hα : Subfibrations.SmoothTwo α) (p : S) {y : B} (hy : y ∈ (A.q p).target) :
    plot (A.raw α) (A.q p).symm y =
      ((k : ℝ)+1)⁻¹ • (A.atlas p).chartPush (l := 2) e O (powerField α (k+1)) y := by
  rw [← A.pushforward_chart (A.regular_power hα (k+1)) p y hy]
  rfl

theorem raw_smooth_charts (hα : Subfibrations.SmoothTwo α) (p : S) :
    ContDiffOn ℝ ∞ (plot (A.raw α) (A.q p).symm) (A.q p).target :=
  (((A.orients p).chartPush_smooth (l := 2)
    (A.regular_power hα (k+1) p)).const_smul ((k:ℝ)+1)⁻¹).congr (fun _ hy => A.plot_raw hα p hy)

theorem raw_smooth (hα : Subfibrations.SmoothTwo α) : Subfibrations.SmoothTwo (A.raw α) :=
  smoothTwo_of_charts A.q A.mem A.forward A.inverse (A.raw_smooth_charts hα)

theorem corrected_smooth (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (hα : Subfibrations.SmoothTwo α) (hζ : Subfibrations.SmoothTwo ζ) :
    Subfibrations.SmoothTwo (A.corrected α ζ) := by
  rw [← A.raw_sub_pull hf hα hζ]
  exact A.raw_smooth (smooth_corrected_input hf hα hζ)

theorem volume_smul (hα : Subfibrations.SmoothTwo α) (r : ℝ) (s : S) :
    A.volume (r • α) s = r^k * A.volume α s := by
  have h : Subfibrations.SmoothTwo (r • α) := fun p U ho hp =>
    (hα p U ho hp).const_smul r
  rw [A.volume_apply h, A.volume_apply hα, fiberVolume_smul]

theorem raw_smul (hα : Subfibrations.SmoothTwo α) (r : ℝ) :
    A.raw (r • α) = r^(k+1) • A.raw α := by
  have h : Subfibrations.SmoothTwo (r • α) := fun p U ho hp =>
    (hα p U ho hp).const_smul r
  funext s
  apply two_ext (A := B)
  intro a b
  change val (A.raw (r • α)) s ![a,b] = r^(k+1) * val (A.raw α) s ![a,b]
  rw [A.raw_apply h, A.raw_apply hα, fiberPair_smul]

theorem corrected_double (hα : Subfibrations.SmoothTwo α) (ζ₁ ζ₂ : Subfibrations.TwoForm B S) :
    A.corrected ((2 : ℝ) • α) (ζ₁ + ζ₂) =
      (2 : ℝ)^k • (A.corrected α ζ₁ + A.corrected α ζ₂) := by
  funext s
  simp only [corrected, A.raw_smul hα, A.volume_smul hα, Pi.smul_apply, Pi.add_apply, pow_succ]
  module

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,B) 1 S] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S]
    {Ω : Subfibrations.TwoForm B S} (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

/-- The exterior degree relative to the given Hermitian base metric. -/
def transgressedDegree (α : Subfibrations.TwoForm (B × V) X) (ζ : Subfibrations.TwoForm B S) :=
  twoDegree Ω hΩ (A.corrected α ζ)

variable [CompactSpace S]

theorem degree_double (hn : 0 < Module.finrank ℂ B)
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (hα : Subfibrations.SmoothTwo α) {ζ₁ ζ₂ : Subfibrations.TwoForm B S}
    (h₁ : Subfibrations.SmoothTwo ζ₁) (h₂ : Subfibrations.SmoothTwo ζ₂) :
    A.transgressedDegree hΩ ((2:ℝ) • α) (ζ₁ + ζ₂) =
      2^k * (A.transgressedDegree hΩ α ζ₁ + A.transgressedDegree hΩ α ζ₂) := by
  unfold transgressedDegree
  rw [A.corrected_double hα,twoDegree_smul Ω hΩ hn]
  have h := twoDegree_addScaled Ω hΩ hn (A.corrected_smooth hf hα h₁)
    (A.corrected_smooth hf hα h₂) 1
  rw [one_smul, one_mul] at h
  rw [h]

end NonlinearBKNMorphism.Bochner.FiberAtlas

