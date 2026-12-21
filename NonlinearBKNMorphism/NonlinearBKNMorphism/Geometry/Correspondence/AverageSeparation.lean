import NonlinearBKNMorphism.Geometry.Correspondence.ChartPatch
import NonlinearBKNMorphism.Geometry.Correspondence.CompactOrbitMean
import NonlinearBKNMorphism.Geometry.Correspondence.FunctionalLiouville

/-!
# Approximation by exact coefficients on a finite chart family

A functional bounded by the sum of the coordinate integral norms
is constant along the complex orbit by Liouville's theorem. Its value
at zero agrees with its value on the compact average. This detects
membership in the closure for the integral norms on all charts at once.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open ChartSeparation Filter MeasureTheory
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {ι : Type*} [Fintype ι] (K : ι → Set E) [∀ i, CompactSpace (K i)]
    {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν]

local notation "A" => (E →L[ℝ] ℂ)

theorem average_separation
    (S : Submodule ℂ (∀ i, C(↥(K i),A))) (e : ℝ → G) (he : DenseRange e)
    (g : ι → ℂ → E → A) (q : ι → G → E → A)
    (hd : ∀ i t, ∀ x ∈ K i, ContDiffAt ℝ 1 (Function.uncurry (g i)) (t,x))
    (hb : ∀ t, ∃ b ∈ S, ∀ i (x : K i), b i x =
      (2 : ℝ)⁻¹ • (fderiv ℝ (fun s => g i s x.val) t 1 +
        Complex.I • fderiv ℝ (fun s => g i s x.val) t Complex.I))
    (hC : ∃ C : ℝ, ∀ t : ℂ, (∑ i, ∫ x in K i, ‖g i t x‖ ∂μ) ≤ C)
    (hq : ∀ i, Continuous (fun p : G × ↥(K i) => q i p.1 p.2.val))
    (hr : ∀ (t : ℝ) i (x : K i), q i (e t) x.val = g i t x.val)
    (hm : ∃ b ∈ S, ∀ i (x : K i) w, b i x w = ∫ k, q i k x.val w ∂ν) :
    ∃ u : ℕ → (∀ i, C(↥(K i),A)), (∀ n, u n ∈ S) ∧
      ∀ i, Tendsto (fun n => patchNorm μ (K i) (u n i - compactVector K g hd 0 i))
        atTop (𝓝 0) := by
  apply exists_patch_sequence μ K S (compactVector K g hd 0)
  intro ℓ hl hl'
  obtain ⟨C',hC'⟩ := hC
  have hbound (t : ℂ) : ‖ℓ (compactVector K g hd t)‖ ≤ C' := by
    refine (hl' _).trans (le_trans ?_ (hC' t))
    apply Finset.sum_le_sum
    intro i _
    exact (patchNorm_eq μ (K i) (isCompact_iff_compactSpace.mpr inferInstance)
      _ (g i t) (fun _ => rfl)).le
  have hconst := functional_liouville K g hd S hb ℓ hl hbound
  let Q : G → (∀ i, C(↥(K i),A)) := fun k i =>
    ⟨fun x => q i k x.val,(hq i).comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨b,hb',heq⟩ := hm
  have hK (t : ℝ) : ℓ (Q (e t)) = ℓ (compactVector K g hd 0) := by
    refine Eq.trans (congrArg ℓ ?_) (hconst t)
    funext i
    exact ContinuousMap.ext fun x => hr t i x
  exact (ChartSeparation.orbit_mean_apply ν e he Q hq ℓ _ hK b heq).symm.trans (hl b hb')

end NonlinearBKNMorphism.ProjectiveMonodromy
