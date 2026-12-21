import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveEnergyControl
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveVolumeTransport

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

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y] [CompactSpace Y]
  {om : Forms n Y} {u : OneForm n Y} {g : ℝ → OneForm n Y}
  {F : ℝ → Y → ℝ} {c : Patch n Y} {K : Set (Coord n)}

def EnergyBalance (om : Forms n Y) (b : OneForm n Y) (f : Y → ℝ) : Prop :=
  Continuous f ∧ (∫ y, f y ∂kahlerVolume om) = 0 ∧
    ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ e, Adapted (om c x) e →
      f (c.param x) = projectedEnergy e (localExterior (b c) x) -
        frameNormSq e (localExterior (b c) x)

omit [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y] [CompactSpace Y] in
private theorem chart_density (ho : Kahler om) (hi : K ⊆ c.dom) :
    ContinuousOn (fun x => symplecticDensity (om c x)) K ∧
      ∀ x ∈ K, 0 < symplecticDensity (om c x) :=
  ⟨(localDensity_continuous n).comp_continuousOn ((ho.1 c).1.continuousOn.mono hi),
    fun x hx => localDensity_pos _ (((ho.1 c).2.2 x (hi hx)).2.2.1)⟩

omit [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y] [CompactSpace Y] in
private theorem chart_cont (hi : K ⊆ c.dom) : ContinuousOn c.param K :=
  fun x hx => (c.hol x (hi hx)).continuousAt.continuousWithinAt

omit [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] in
theorem positive_chart_limit (ho : Kahler om)
    (hg : StrongGraphApproximation om u g)
    (hf : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), EnergyBalance om (g ε) (F ε))
    (hc : SmoothPatch c) (hk : IsCompact K) (hi : K ⊆ c.dom) :
    Tendsto (fun ε => ∫ y in c.param '' K, max (F ε y) 0 ∂kahlerVolume om)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨e,he,ha⟩ := smoothAdaptedChartFrame ho c
  have hp : SmallMass K (fun ε x => max (F ε (c.param x)) 0) := by
    apply (projectedEnergy_small hg hc hk hi he ha).mono
    filter_upwards [hf] with ε hε x hx
    rw [hε.2.2 c x (hi hx) (e x) (ha x (hi hx))]
    exact max_le (sub_le_self _ (frameNormSq_nonneg _ _)) (projectedEnergy_nonneg _ _)
  obtain ⟨hr,hp'⟩ := chart_density ho hi
  have ht := (hp.mul hk hr (fun x hx => (hp' x hx).le)).tendsto hk
  have ha' : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      ContinuousOn (fun x => symplecticDensity (om c x) * max (F ε (c.param x)) 0) K ∧
      ∀ x ∈ K, 0 ≤ symplecticDensity (om c x) * max (F ε (c.param x)) 0 := by
    filter_upwards [hf] with ε hε
    exact ⟨hr.mul ((hε.1.max continuous_const).comp_continuousOn (chart_cont hi)),
      fun x hx => mul_nonneg (hp' x hx).le (le_max_right _ _)⟩
  apply (ht ha').congr'
  filter_upwards [hf] with ε hε
  exact (volumeIntegralChart ho c hk hi _ (hε.1.max continuous_const)).symm

/- The compact chart supports of the partition cover the manifold. -/
omit [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y] [CompactSpace Y] in
theorem compact_chart_cover (A : AtlasPartition n Y) (y : Y) :
    ∃ p : A.points, y ∈ (A.chart p).param '' tsupport (chartCut A p) := by
  by_contra! hn
  have hw (p : A.points) : A.weight p y = 0 := by
    by_cases hy : y ∈ chartSet (A.chart p)
    · obtain ⟨x,hx,rfl⟩ := hy
      have h : x ∉ tsupport (chartCut A p) := fun h => hn p ⟨x,h,rfl⟩
      have hz := image_eq_zero_of_notMem_tsupport h
      simpa only [chartCut,indicator_of_mem hx,Function.comp_apply] using hz
    · exact A.supp p y hy
  have hh := A.partition y
  rw [Finset.sum_eq_zero (fun i _ => hw i)] at hh
  exact zero_ne_one hh

theorem positive_global_limit (ho : Kahler om)
    (hg : StrongGraphApproximation om u g)
    (hf : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), EnergyBalance om (g ε) (F ε)) :
    Tendsto (fun ε => ∫ y, max (F ε y) 0 ∂kahlerVolume om)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  let : IsFiniteMeasure (kahlerVolume om) := volume_finite ho
  obtain ⟨A⟩ := finiteAtlasPartition n Y
  let S := fun p : A.points => (A.chart p).param '' tsupport (chartCut A p)
  have hm (p : A.points) : MeasurableSet (S p) :=
    ((A.local_spec p).2.1.isCompact.image_of_continuousOn
      (chart_cont (A.local_spec p).2.2)).measurableSet
  have ht (p : A.points) := positive_chart_limit ho hg hf
    (A.smooth_chart p) (A.local_spec p).2.1.isCompact (A.local_spec p).2.2
  have hs := tendsto_finsetSum (f := fun p ε =>
    ∫ y in S p, max (F ε y) 0 ∂kahlerVolume om) (a := fun _ => (0 : ℝ))
      Finset.univ (fun p _ => ht p)
  rw [Finset.sum_const_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun _ => integral_nonneg fun _ => le_max_right _ _) ?_
  filter_upwards [hf] with ε hε
  let f := fun y => max (F ε y) 0
  have hfi : Integrable f (kahlerVolume om) :=
    (hε.1.max continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw (p : A.points) := hfi.indicator (hm p)
  have he (p : A.points) : (∫ y in S p, f y ∂kahlerVolume om) =
      ∫ y, (S p).indicator f y ∂kahlerVolume om := (integral_indicator (hm p)).symm
  change (∫ y, f y ∂kahlerVolume om) ≤ ∑ p, ∫ y in S p, f y ∂kahlerVolume om
  simp_rw [he]
  rw [← integral_finsetSum (f := fun p => (S p).indicator f) Finset.univ (fun p _ => hw p)]
  apply integral_mono hfi (integrable_finsetSum Finset.univ (fun p _ => hw p))
  intro y
  obtain ⟨p,hp⟩ := compact_chart_cover A y
  have hh (i : A.points) (_ : i ∈ (Finset.univ : Finset A.points)) :
      0 ≤ (S i).indicator f y := by
    by_cases h : y ∈ S i
    · rw [indicator_of_mem h]; exact le_max_right _ _
    · rw [indicator_of_notMem h]
  exact (indicator_of_mem (show y ∈ S p from hp) f).symm.le.trans
    (Finset.single_le_sum hh (Finset.mem_univ p))

theorem negative_global_limit (ho : Kahler om)
    (hg : StrongGraphApproximation om u g)
    (hf : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), EnergyBalance om (g ε) (F ε)) :
    Tendsto (fun ε => ∫ y, max (F ε y) 0 - F ε y ∂kahlerVolume om)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  let : IsFiniteMeasure (kahlerVolume om) := volume_finite ho
  apply (positive_global_limit ho hg hf).congr'
  filter_upwards [hf] with ε hε
  have hi : Integrable (F ε) (kahlerVolume om) :=
    hε.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : Integrable (fun y => max (F ε y) 0) (kahlerVolume om) :=
    (hε.1.max continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hp hi,hε.2.1,sub_zero]

theorem negative_chart_small (ho : Kahler om)
    (hg : StrongGraphApproximation om u g)
    (hf : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), EnergyBalance om (g ε) (F ε))
    (hk : IsCompact K) (hi : K ⊆ c.dom) :
    SmallMass K (fun ε x => max (F ε (c.param x)) 0 - F ε (c.param x)) := by
  let : IsFiniteMeasure (kahlerVolume om) := volume_finite ho
  let r := fun ε y => max (F ε y) 0 - F ε y
  have hr (ε : ℝ) (y : Y) : 0 ≤ r ε y := sub_nonneg.mpr (le_max_left _ _)
  have ht : Tendsto (fun ε => ∫ y in c.param '' K, r ε y ∂kahlerVolume om)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (negative_global_limit ho hg hf) (Eventually.of_forall fun ε => integral_nonneg (hr ε)) ?_
    filter_upwards [hf] with ε hε
    have hc : Continuous (r ε) := (hε.1.max continuous_const).sub hε.1
    exact setIntegral_le_integral
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall (hr ε))
  let ρ := fun x => symplecticDensity (om c x)
  obtain ⟨hρ,hp⟩ := chart_density ho hi
  have hm : SmallMass K (fun ε x => ρ x * r ε (c.param x)) := by
    apply SmallMass.of_limit hk
    · filter_upwards [hf] with ε hε
      have hc : Continuous (r ε) := (hε.1.max continuous_const).sub hε.1
      exact ⟨hρ.mul (hc.comp_continuousOn (chart_cont hi)),
        fun x hx => mul_nonneg (hp x hx).le (hr ε _)⟩
    · apply ht.congr'
      filter_upwards [hf] with ε hε
      exact volumeIntegralChart ho c hk hi (r ε) ((hε.1.max continuous_const).sub hε.1)
  have hi' : ContinuousOn (fun x => (ρ x)⁻¹) K :=
    hρ.inv₀ (fun x hx => (hp x hx).ne')
  apply (hm.mul hk hi' (fun x hx => inv_nonneg.mpr (hp x hx).le)).mono
  refine Eventually.of_forall fun ε x hx => ?_
  rw [inv_mul_cancel_left₀ (show ρ x ≠ 0 from (hp x hx).ne')]

theorem full_derivative_limit (ho : Kahler om)
    (hg : StrongGraphApproximation om u g)
    (hf : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), EnergyBalance om (g ε) (F ε))
    (hc : SmoothPatch c) (hk : IsCompact K) (hi : K ⊆ c.dom) (v w : Coord n) :
    ChartDecay (fun ε => K.indicator (fun x => localExterior (g ε c) x v w)) := by
  obtain ⟨e,he,ha⟩ := smoothAdaptedChartFrame ho c
  have hm : SmallMass K (fun ε x => frameNormSq (e x) (localExterior (g ε c) x)) := by
    apply ((projectedEnergy_small hg hc hk hi he ha).add
      (negative_chart_small ho hg hf hk hi)).mono
    filter_upwards [hf] with ε hε x hx
    have heq := hε.2.2 c x (hi hx) (e x) (ha x (hi hx))
    linarith only [heq,le_max_right (F ε (c.param x)) 0]
  have ht := frameNormSq_small (T := fun ε x => localExterior (g ε c) x) ho hk hi he ha hm v w
  apply ht.decay hk.measurableSet
  filter_upwards [hg.1] with ε hε
  have hd : ContinuousOn (fderiv ℝ (g ε c)) K :=
    fun x hx => ((hε.1 c hc x (hi hx)).continuousAt_fderiv (by simp)).continuousWithinAt
  have hs (i j : Coord n) : ContinuousOn (fun x => fderiv ℝ (g ε c) x i j) K :=
    (hd.clm_apply continuousOn_const).clm_apply continuousOn_const
  exact ((hs v w).sub (hs w v)).aestronglyMeasurable hk.measurableSet

/-- The genuine smooth integral identity is enough for distributional
vanishing. No estimates on the unmollified derivative are assumed. -/
theorem closed_of_energy_balance (ho : Kahler om) (hu : Compatible u)
    (hl : ∀ c : Patch n Y, SmoothPatch c → ∀ K, IsCompact K → K ⊆ c.dom →
      MemLp (u c) 2 ((chartLebesgue n).restrict K))
    (ht : Primitive om u) (ha : TypeOneOne u)
    (hE : ∀ b : OneForm n Y, SmoothCovectorField b → ∃ f, EnergyBalance om b f) :
    Closed u := by
  obtain ⟨g,hg⟩ := strongGraphApproximation ho hu hl ht ha
  have H (ε : ℝ) : ∃ f, SmoothCovectorField (g ε) → EnergyBalance om (g ε) f := by
    by_cases hs : SmoothCovectorField (g ε)
    · obtain ⟨f,hf⟩ := hE (g ε) hs
      exact ⟨f,fun _ => hf⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  choose F hF using H
  have hf := hg.1.mono (fun ε h => hF ε h)
  exact closed_of_smooth_limits hl hg.1 (fun c hc K hk hi => (hg.2 c hc K hk hi).1)
    (fun _ hc _ hk hi => full_derivative_limit ho hg hf hc hk hi)

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
end
