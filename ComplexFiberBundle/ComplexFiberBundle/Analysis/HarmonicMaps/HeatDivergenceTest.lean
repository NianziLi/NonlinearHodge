import Mathlib

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma compactProduct (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {K : Set E} (hk : IsCompact K) {ψ f : E → ℝ} (hψ : Continuous ψ)
    (hs : ∀ z ∉ K, ψ z = 0) (hf : ∀ z ∈ K, ContinuousAt f z) :
    Integrable (fun z => ψ z * f z) μ := by
  have hc : ContinuousOn f K := fun z hz => (hf z hz).continuousWithinAt
  exact ((hψ.continuousOn.mul hc).integrableOn_compact hk).integrable_of_forall_notMem_eq_zero
    (fun z hz => mul_eq_zero_of_left (hs z hz) _)

private lemma componentTest (t : ℝ) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (F : E × ℝ → ℝ)
    (hF : ∀ z ∈ tsupport χ, ContDiffAt ℝ ∞ F (z,t)) (v : E) :
    let μ := (Module.finBasis ℝ E).addHaar
    let f := fun z => χ z * fderiv ℝ F (z,t) (v,0)
    let g := fun z => fderiv ℝ χ z v * F (z,t)
    Integrable f μ ∧ Integrable g μ ∧ (∫ z, f z ∂μ) = -(∫ z, g z ∂μ) := by
  let μ := (Module.finBasis ℝ E).addHaar
  let w := fun z => F (z,t)
  have hw (z) (hz : z ∈ tsupport χ) : ContDiffAt ℝ ∞ w z :=
    (hF z hz).comp z (contDiffAt_id.prodMk contDiffAt_const)
  have he : (fun z => χ z * fderiv ℝ F (z,t) (v,0)) =
      fun z => χ z * fderiv ℝ w z v := by
    funext z
    by_cases hz : z ∈ tsupport χ
    · have hu := ((hF z hz).differentiableAt (by simp)).hasFDerivAt
      have hd := hu.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z t)
      exact congrArg (fun r => χ z * r) (DFunLike.congr_fun hd.fderiv v).symm
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have h0 (z) (hz : z ∉ tsupport χ) := image_eq_zero_of_notMem_tsupport hz
  have h1 : Continuous (fun z => fderiv ℝ χ z v) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : ∀ z ∉ tsupport χ, fderiv ℝ χ z v = 0 := by
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ hz]
    rfl
  have hi := compactProduct μ hk hχ.continuous h0
    (f := fun z => fderiv ℝ w z v)
    (fun z hz => ((hw z hz).continuousAt_fderiv (by simp)).clm_apply continuousAt_const)
  have hi' := compactProduct μ hk h1 h2 (f := w) (fun z hz => (hw z hz).continuousAt)
  have hi₀ := compactProduct μ hk hχ.continuous h0 (f := w) (fun z hz => (hw z hz).continuousAt)
  dsimp only
  rw [he]
  exact ⟨hi,hi',integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi' hi hi₀
    (fun z _ => hχ.differentiable (by simp) z)
    (fun z hz => (hw z hz).differentiableAt (by simp))⟩

/-- Integrating the weighted spatial divergence against a compact test
only requires regularity of the flux near the support of the test. -/
theorem test_density_divergence (t : ℝ) (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hk : HasCompactSupport χ) (ρ : E → ℝ) (J : E × ℝ → E)
    (hflux : ∀ (z : E), z ∈ tsupport χ → ∀ i, ContDiffAt ℝ ∞
      (fun p : E × ℝ => ρ p.1 * (Module.finBasis ℝ E).coord i (J p)) (z,t)) :
    let μ := (Module.finBasis ℝ E).addHaar
    let f := fun z : E => χ z * ∑ i, fderiv ℝ
      (fun p : E × ℝ => ρ p.1 * (Module.finBasis ℝ E).coord i (J p)) (z,t)
        (Module.finBasis ℝ E i,0)
    let g := fun z : E => ρ z * fderiv ℝ χ z (J (z,t))
    Integrable f μ ∧ Integrable g μ ∧ (∫ z, f z ∂μ) = -(∫ z, g z ∂μ) := by
  let b := Module.finBasis ℝ E
  let μ := b.addHaar
  let F := fun i (p : E × ℝ) => ρ p.1 * b.coord i (J p)
  let f := fun i (z : E) => χ z * fderiv ℝ (F i) (z,t) (b i,0)
  let g := fun i (z : E) => fderiv ℝ χ z (b i) * F i (z,t)
  have hc (i) : Integrable (f i) μ ∧ Integrable (g i) μ ∧
      (∫ z, f i z ∂μ) = -(∫ z, g i z ∂μ) :=
    componentTest t hχ hk (F i) (fun z hz => hflux z hz i) (b i)
  have hf : (fun z => χ z * ∑ i, fderiv ℝ (F i) (z,t) (b i,0)) =
      fun z => ∑ i, f i z := by
    funext z
    rw [Finset.mul_sum]
  have hg : (fun z => ρ z * fderiv ℝ χ z (J (z,t))) = fun z => ∑ i, g i z := by
    funext z
    have he := congrArg (fderiv ℝ χ z) (b.sum_repr (J (z,t)))
    simp only [map_sum, map_smul, smul_eq_mul] at he
    rw [← he, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ρ z * (b.coord i (J (z,t)) * fderiv ℝ χ z (b i)) =
      fderiv ℝ χ z (b i) * (ρ z * b.coord i (J (z,t)))
    ring
  have hi (i) (_ : i ∈ Finset.univ) := (hc i).1
  have hj (i) (_ : i ∈ Finset.univ) := (hc i).2.1
  dsimp only
  rw [hf, hg]
  refine ⟨integrable_finsetSum _ hi, integrable_finsetSum _ hj, ?_⟩
  rw [integral_finsetSum _ hi, integral_finsetSum _ hj, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (hc i).2.2

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
