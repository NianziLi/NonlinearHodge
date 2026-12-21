import NonlinearBKNMorphism.Geometry.Correspondence.ChartSeparation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A continuous functional on the average of a dense orbit

Joint continuity on each chart is continuity into the product of spaces
of continuous maps. Compactness makes this map Bochner integrable. The
coordinate evaluations and the given complex functional commute with
that integral, while density determines the functional on the whole orbit.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChartSeparation

open MeasureTheory

/-- Joint continuity gives continuity for the chartwise sup norms. -/
theorem orbit_continuous {G A ι : Type*} [TopologicalSpace G] [TopologicalSpace A]
    {K : ι → Type*} [∀ i, TopologicalSpace (K i)] (g : G → ∀ i, C(K i,A))
    (hg : ∀ i, Continuous (fun p : G × K i => g p.1 i p.2)) : Continuous g :=
  continuous_pi fun i => ContinuousMap.continuous_of_continuous_uncurry _ (hg i)

variable {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] {K : ι → Type*} [∀ i, TopologicalSpace (K i)]
    [∀ i, CompactSpace (K i)]

section General

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]

omit [NormedSpace ℂ A] [CompleteSpace A] in
theorem orbit_integrable (g : G → ∀ i, C(K i,A))
    (hg : ∀ i, Continuous (fun p : G × K i => g p.1 i p.2)) : Integrable g μ :=
  (orbit_continuous g hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem orbit_integral_eval (g : G → ∀ i, C(K i,A))
    (hg : ∀ i, Continuous (fun p : G × K i => g p.1 i p.2)) (i : ι) (x : K i) :
    (∫ k, g k ∂μ) i x = ∫ k, g k i x ∂μ := by
  let L : (∀ j, C(K j,A)) →L[ℂ] A :=
    (ContinuousMap.evalCLM ℂ x).comp (ContinuousLinearMap.proj i)
  exact (L.integral_comp_comm (orbit_integrable μ g hg)).symm

/-- Constancy along a dense real orbit passes to its compact average. -/
theorem orbit_mean (e : ℝ → G) (he : DenseRange e)
    (g : G → ∀ i, C(K i,A)) (hg : ∀ i, Continuous (fun p : G × K i => g p.1 i p.2))
    (ℓ : (∀ i, C(K i,A)) →L[ℂ] ℂ) (a : ℂ) (ha : ∀ t, ℓ (g (e t)) = a)
    (h : ∀ i, C(K i,A)) (hh : ∀ i x, h i x = ∫ k, g k i x ∂μ) :
    ℓ h = a := by
  have hc : ℓ ∘ g = (fun _ => a) :=
    he.equalizer (ℓ.continuous.comp (orbit_continuous g hg)) continuous_const (funext ha)
  have hmean : h = ∫ k, g k ∂μ := by
    funext i
    apply ContinuousMap.ext
    intro x
    exact (hh i x).trans (orbit_integral_eval μ g hg i x).symm
  rw [hmean,← ℓ.integral_comp_comm (orbit_integrable μ g hg)]
  simp_rw [show ∀ k, ℓ (g k) = a from congrFun hc]
  simp

end General

section Covectors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A covector-valued average can be specified by its scalar evaluations
on individual real vectors. -/
theorem orbit_mean_apply (e : ℝ → G) (he : DenseRange e)
    (g : G → ∀ i, C(K i,E →L[ℝ] ℂ))
    (hg : ∀ i, Continuous (fun p : G × K i => g p.1 i p.2))
    (ℓ : (∀ i, C(K i,E →L[ℝ] ℂ)) →L[ℂ] ℂ)
    (a : ℂ) (ha : ∀ t, ℓ (g (e t)) = a)
    (h : ∀ i, C(K i,E →L[ℝ] ℂ)) (hh : ∀ i x y, h i x y = ∫ k, g k i x y ∂μ) :
    ℓ h = a := by
  refine orbit_mean μ e he g hg ℓ a ha h ?_
  intro i x
  have hi : Integrable (fun k => g k i x) μ :=
    ((hg i).comp (continuous_id.prodMk (continuous_const (y := x)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply ContinuousLinearMap.ext
  intro y
  exact (hh i x y).trans (ContinuousLinearMap.integral_apply hi y).symm

end Covectors

end NonlinearBKNMorphism.ChartSeparation
