import NonlinearBKNMorphism.Cohomology.Transgression.NormalizedDegree

/-!
# The mean form without a closed ambient form

The pointwise normalization makes sense whenever the fiber volume is
nonzero. In particular, the graph degree identity with one mean-zero
summand does not require constancy of the fiber volume.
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

variable {α : Subfibrations.TwoForm (B × V) X}

theorem meanForm_smooth_of_nonzero (hα : Subfibrations.SmoothTwo α)
    (hv : ∀ s, A.volume α s ≠ 0) : Subfibrations.SmoothTwo (A.meanForm α) := by
  apply smoothTwo_of_charts A.q A.mem A.forward A.inverse
  intro p
  have h : ContDiffOn ℝ ∞ (fun y => A.volume α ((A.q p).symm y)) (A.q p).target :=
    ((A.orients p).volume_smooth hα).congr (fun y hy => A.volume_chart hα p y hy)
  exact (h.inv (fun _ _ => hv _)).smul (A.raw_smooth_charts hα p)

theorem mean_zero_form (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (hα : Subfibrations.SmoothTwo α) (hv : ∀ s, A.volume α s ≠ 0) :
    A.raw (A.normalized α) = 0 := by
  rw [normalized,A.raw_sub_pull hf hα (A.meanForm_smooth_of_nonzero hα hv)]
  exact A.corrected_mean α hv

variable {W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace Z] [ChartedSpace W Z] {u : X → Z} {ωX : Subfibrations.TwoForm W Z}
    (P : FiberAtlas f e (Subfibrations.pullTwo (B × V) u ωX))
    (surj : Function.Surjective f)
    (hu : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,W) ∞ u)
    (hω : Subfibrations.SmoothTwo ωX)

include surj hu hω

theorem graph_mean_form (ζ : Subfibrations.TwoForm B S) :
    P.corrected (graphInput u ωX) (P.meanForm (Subfibrations.pullTwo (B × V) u ωX) + ζ) =
      (2:ℝ)^k • P.corrected (Subfibrations.pullTwo (B × V) u ωX) ζ := by
  rw [P.graph_transgressed_form hu hω,
    P.corrected_mean _ (fun s => (P.volume_pos surj s).ne'),zero_add]

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,B) 1 S] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S]
    {Ω : Subfibrations.TwoForm B S} (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

/-- Remark 6.15, including the case of varying fiber volume. -/
theorem graph_mean_degree (hn : 0 < Module.finrank ℂ B) (ζ : Subfibrations.TwoForm B S) :
    P.transgressedDegree hΩ (graphInput u ωX)
        (P.meanForm (Subfibrations.pullTwo (B × V) u ωX) + ζ) =
      2^k * P.transgressedDegree hΩ (Subfibrations.pullTwo (B × V) u ωX) ζ := by
  unfold transgressedDegree
  rw [P.graph_mean_form surj hu hω,twoDegree_smul Ω hΩ hn]

end NonlinearBKNMorphism.Bochner.FiberAtlas

