import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveStrongGraph
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexJacobian

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [T2Space Y]

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y]
  {c d : Patch n Y} {K : Set (Coord n)}

omit [T2Space Y] [BorelSpace Y] in
private theorem transition_contDiff {x : Coord n}
    (hx : x ∈ c.dom) (hi : c.param x ∈ chartSet d) :
    ContDiffAt ℂ ∞ (changeParam c d) x := by
  let U := c.dom ∩ c.param ⁻¹' chartSet d
  have hu : U ∈ 𝓝 x := inter_mem (c.openDom.mem_nhds hx)
    ((c.hol x hx).continuousAt (d.openImage.mem_nhds hi))
  have hd : DifferentiableOn ℂ (changeParam c d) (interior U) := by
    intro y hy
    have hm : y ∈ U := interior_subset hy
    exact (transition_data c d hm.1 hm.2).2.1.differentiableWithinAt
  exact (NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_contDiffOn_complex
    isOpen_interior hd).contDiffAt (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hu))

omit [T2Space Y] in
theorem allPatchesSmooth (c : Patch n Y) : SmoothPatch c := by
  constructor
  · intro x hx
    obtain ⟨d,hd,hi⟩ := smoothPatchCover (n := n) (c.param x)
    have hh := transition_data c d hx hi
    have hg := contMDiffAt_iff_contDiffAt.mpr (transition_contDiff hx hi)
    have hs := (hd.1.contMDiffAt (d.openDom.mem_nhds hh.1)).comp x hg
    exact (hs.congr_of_eventuallyEq hh.2.2).contMDiffWithinAt
  · intro y hy
    obtain ⟨d,hd,hi⟩ := smoothPatchCover (n := n) y
    have hy' : d.param (reader d y) ∈ chartSet c := by rw [(readSpec d hi).2.1]; exact hy
    have hg := contMDiffAt_iff_contDiffAt.mpr (transition_contDiff (readSpec d hi).1 hy')
    have hs := hg.comp y (hd.2.contMDiffAt (d.openImage.mem_nhds hi))
    have he : reader c =ᶠ[𝓝 y] changeParam d c ∘ reader d := by
      filter_upwards [d.openImage.mem_nhds hi] with z hz
      exact congrArg (reader c) (readSpec d hz).2.1.symm
    exact (hs.congr_of_eventuallyEq he).contMDiffWithinAt

private theorem pair_zero {f : ℝ → Coord n → ℝ} {ψ : Coord n → ℝ}
    (hψ : MemLp ψ 2 (chartLebesgue n))
    (hme : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (f ε) (chartLebesgue n))
    (h : ChartDecay f) :
    Tendsto (fun ε => ∫ x, ψ x * f ε x ∂chartLebesgue n) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  let μ := chartLebesgue n
  have ht := (Real.continuous_sqrt.tendsto 0).comp h.2
  rw [Real.sqrt_zero] at ht
  have hu := ht.const_mul ‖hψ.toLp ψ‖
  rw [mul_zero] at hu
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hme,h.1] with ε hm hε
  have hf : MemLp (f ε) 2 μ := (memLp_two_iff_integrable_sq hm).mpr hε
  have he : inner ℝ (hψ.toLp ψ) (hf.toLp (f ε)) =
      ∫ x, ψ x * f ε x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hψ.coeFn_toLp] with x hx hy
    rw [hx,hy,Real.inner_apply]
  have he' : (∫ x, f ε x ^ 2 ∂μ) = ‖hf.toLp (f ε)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx,Real.inner_apply,pow_two]
  change ‖∫ x, ψ x * f ε x ∂μ‖ ≤ _ * Real.sqrt (∫ x, f ε x ^ 2 ∂μ)
  rw [← he,he',Real.sqrt_sq (norm_nonneg _)]
  exact norm_inner_le_norm _ _

private theorem compact_pair {ψ f : Coord n → ℝ} (hk : IsCompact K)
    (hψ : Continuous ψ) (hs : ∀ x ∉ K, ψ x = 0) (hf : ContinuousOn f K) :
    Integrable (fun x => ψ x * f x) (chartLebesgue n) := by
  have ht : Function.support (fun x => ψ x * f x) ⊆ K := by
    intro x hx
    by_contra hn
    exact hx (by simp [hs x hn])
  exact (integrableOn_iff_integrable_of_support_subset ht).mp
    (ContinuousOn.integrableOn_compact hk (hψ.continuousOn.mul hf))

private theorem pair_limit {f : ℝ → Coord n → ℝ} {a ψ : Coord n → ℝ}
    (hk : IsCompact K) (hψ : Continuous ψ) (hs : ∀ x ∉ K, ψ x = 0)
    (ha : MemLp a 2 ((chartLebesgue n).restrict K))
    (hf : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ContinuousOn (f ε) K)
    (h : ChartDecay (fun ε => K.indicator (fun z => f ε z - a z))) :
    Tendsto (fun ε => ∫ x, ψ x * f ε x ∂chartLebesgue n)
      (𝓝[≠] (0 : ℝ)) (𝓝 (∫ x, ψ x * a x ∂chartLebesgue n)) := by
  have hψ' : MemLp ψ 2 (chartLebesgue n) :=
    hψ.memLp_of_hasCompactSupport (HasCompactSupport.intro hk hs)
  have hm : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      AEStronglyMeasurable (K.indicator (fun z => f ε z - a z)) (chartLebesgue n) := by
    filter_upwards [hf] with ε hε
    apply (aestronglyMeasurable_indicator_iff hk.measurableSet).mpr
    exact (hε.aestronglyMeasurable hk.measurableSet).sub ha.aestronglyMeasurable
  have hi : Integrable (fun x => ψ x * a x) (chartLebesgue n) := by
    have ht : Function.support (fun x => ψ x * a x) ⊆ K := by
      intro x hx
      by_contra hn
      exact hx (by simp [hs x hn])
    exact (integrableOn_iff_integrable_of_support_subset ht).mp
      ((hψ'.restrict K).integrable_mul ha)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply (tendsto_zero_iff_norm_tendsto_zero.mp (pair_zero hψ' hm h)).congr'
  filter_upwards [hf] with ε hε
  rw [← integral_sub (compact_pair hk hψ hs hε) hi]
  apply congrArg norm
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx,mul_sub]
  · rw [hs x hx]
    simp

omit [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y] in
private theorem pair_by_parts {φ : Coord n → ℝ} (hφ : Test c φ)
    {a : Coord n → Covector n} (ha : ∀ z ∈ c.dom, ContDiffAt ℝ ∞ a z)
    (v w : Coord n) :
    (∫ x, -(fderiv ℝ φ x v) * a x w ∂chartLebesgue n) =
      ∫ x, φ x * fderiv ℝ a x v w ∂chartLebesgue n := by
  let g := fun x => a x w
  have hg (x) (hx : x ∈ c.dom) : ContDiffAt ℝ ∞ g x :=
    (ha x hx).clm_apply contDiffAt_const
  have hk := hφ.2.1.isCompact
  have hgc : ContinuousOn g (tsupport φ) :=
    fun x hx => (hg x (hφ.2.2 hx)).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun x => fderiv ℝ g x v) (tsupport φ) := fun x hx =>
    (((hg x (hφ.2.2 hx)).continuousAt_fderiv (by simp)).clm_apply
      continuousAt_const).continuousWithinAt
  have hd : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs (x) (hx : x ∉ tsupport φ) : fderiv ℝ φ x v = 0 := by
    have ht : x ∉ tsupport (fderiv ℝ φ) := fun h => hx (tsupport_fderiv_subset ℝ h)
    rw [image_eq_zero_of_notMem_tsupport ht]; rfl
  have hzero (x) (hx : x ∉ tsupport φ) : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hid := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := φ) (g := g) (v := v) (compact_pair hk hd hs hgc)
    (compact_pair hk hφ.1.continuous hzero hc) (compact_pair hk hφ.1.continuous hzero hgc)
    (fun z _ => hφ.1.differentiable (by simp) z)
    (fun z hz => (hg z (hφ.2.2 hz)).differentiableAt (by simp))
  simp only [neg_mul,integral_neg]
  refine hid.symm.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport φ
  · have hh := ((ha x (hφ.2.2 hx)).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const w x (𝕜 := ℝ))
    unfold g
    rw [hh.fderiv,ContinuousLinearMap.comp_zero,zero_add]
    rfl
  · rw [hzero x hx]
    simp

omit [T2Space Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
private theorem ext_smooth {φ : Coord n → ℝ} (hφ : Test c φ)
    {a : Coord n → Covector n} (ha : ∀ z ∈ c.dom, ContDiffAt ℝ ∞ a z)
    (v w : Coord n) :
    ext a v w φ = ∫ x, φ x * localExterior a x v w ∂chartLebesgue n := by
  have hi (v w : Coord n) :
      Integrable (fun x => φ x * fderiv ℝ a x v w) (chartLebesgue n) :=
    compact_pair hφ.2.1.isCompact hφ.1.continuous
      (fun _ hx => image_eq_zero_of_notMem_tsupport hx)
      (fun x hx => ((((ha x (hφ.2.2 hx)).continuousAt_fderiv (by simp)).clm_apply
        continuousAt_const).clm_apply continuousAt_const).continuousWithinAt)
  rw [ext,pair_by_parts hφ ha v w,pair_by_parts hφ ha w v,← integral_sub (hi v w) (hi w v)]
  simp only [localExterior,altJet_apply,mul_sub]

omit [T2Space Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
private theorem test_component {u : OneForm n Y} {g : ℝ → OneForm n Y}
    {φ : Coord n → ℝ} (hφ : Test c φ) (hc : SmoothPatch c)
    (hu : MemLp (u c) 2 ((chartLebesgue n).restrict (tsupport φ)))
    (hs : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), SmoothCovectorField (g ε))
    (v w : Coord n)
    (hg : ChartDecay (fun ε => (tsupport φ).indicator (fun x => g ε c x w - u c x w))) :
    Tendsto (fun ε => ∫ x, -(fderiv ℝ φ x v) * g ε c x w ∂chartLebesgue n)
      (𝓝[≠] (0 : ℝ)) (𝓝 (∫ x, -(fderiv ℝ φ x v) * u c x w ∂chartLebesgue n)) := by
  have hm : MemLp (fun x => u c x w) 2 ((chartLebesgue n).restrict (tsupport φ)) := by
    have hw : Continuous (fun l : Covector n => l w) := continuous_id.clm_apply continuous_const
    refine (hu.norm.const_mul ‖w‖).mono (hw.comp_aestronglyMeasurable hu.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),mul_comm]
    exact (u c x).le_opNorm w
  have hd : Continuous (fun x => -(fderiv ℝ φ x v)) :=
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).neg
  apply pair_limit (f := fun ε x => g ε c x w) hφ.2.1.isCompact hd _ hm _ hg
  · intro x hx
    have hn : x ∉ tsupport (fderiv ℝ φ) := fun h => hx (tsupport_fderiv_subset ℝ h)
    simp [image_eq_zero_of_notMem_tsupport hn]
  · filter_upwards [hs] with ε hε
    exact fun x hx => ((hε.1 c hc x (hφ.2.2 hx)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt

omit [T2Space Y] in
/-- Strong convergence of smooth covectors and vanishing of their full
exterior derivatives on compact chart subsets imply distributional closure.
All holomorphic patches, including those given just by differentiability,
are tested. -/
theorem closed_of_smooth_limits {u : OneForm n Y} {g : ℝ → OneForm n Y}
    (hl : ∀ c : Patch n Y, SmoothPatch c → ∀ K, IsCompact K → K ⊆ c.dom →
      MemLp (u c) 2 ((chartLebesgue n).restrict K))
    (hs : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), SmoothCovectorField (g ε))
    (hg : ∀ c : Patch n Y, SmoothPatch c → ∀ K, IsCompact K → K ⊆ c.dom →
      ∀ v, ChartDecay (fun ε => K.indicator (fun x => g ε c x v - u c x v)))
    (hd : ∀ c : Patch n Y, SmoothPatch c → ∀ K, IsCompact K → K ⊆ c.dom →
      ∀ v w, ChartDecay (fun ε => K.indicator (fun x => localExterior (g ε c) x v w))) :
    Closed u := by
  intro c φ hφ v w
  have hc := allPatchesSmooth c
  have hk := hφ.2.1.isCompact
  have hi := hφ.2.2
  have hm := hl c hc _ hk hi
  have hh (v w : Coord n) := test_component hφ hc hm hs v w (hg c hc _ hk hi w)
  have he : Tendsto (fun ε => ext (g ε c) v w φ) (𝓝[≠] (0 : ℝ)) (𝓝 (ext (u c) v w φ)) :=
    (hh v w).sub (hh w v)
  have hz := hd c hc _ hk hi v w
  have ha : MemLp (fun _ : Coord n => (0 : ℝ)) 2
      ((chartLebesgue n).restrict (tsupport φ)) := MemLp.zero
  have ht : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ContinuousOn
      (fun x => localExterior (g ε c) x v w) (tsupport φ) := by
    filter_upwards [hs] with ε hε
    have hu : ContinuousOn (fderiv ℝ (g ε c)) (tsupport φ) :=
      fun x hx => ((hε.1 c hc x (hi hx)).continuousAt_fderiv (by simp)).continuousWithinAt
    simp only [localExterior,altJet_apply]
    exact ((hu.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
      ((hu.clm_apply continuousOn_const).clm_apply continuousOn_const)
  have hlim := pair_limit hk hφ.1.continuous (fun _ hn => image_eq_zero_of_notMem_tsupport hn)
    ha ht (by simpa only [sub_zero] using hz)
  simp only [mul_zero,integral_zero] at hlim
  apply tendsto_nhds_unique he
  apply hlim.congr'
  filter_upwards [hs] with ε hε
  exact (ext_smooth hφ (hε.1 c hc) v w).symm

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
end
