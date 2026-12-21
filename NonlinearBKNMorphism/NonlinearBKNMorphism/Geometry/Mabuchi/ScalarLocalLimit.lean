import NonlinearBKNMorphism.Geometry.Mabuchi.DistributionalHolomorphicDefect

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology InnerProductSpace Matrix ENNReal
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {A : Forms n Y}
  [BorelSpace Y]

/-- On a compact chart set the smooth positive density has a uniform
lower bound. The resulting measure inequality also controls pullbacks
of arbitrary representatives of L² classes. -/
private lemma compactParamMeasure (hA : Kahler A) (c : Patch n Y)
    {K : Set (Coord n)} (hk : IsCompact K) (hs : K ⊆ c.dom) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      Measure.map c.param ((chartLebesgue n).restrict K) ≤ C • kahlerVolume A := by
  obtain he | hn := K.eq_empty_or_nonempty
  · subst K
    refine ⟨1, by simp, ?_⟩
    simp only [Measure.restrict_empty, Measure.map_zero, one_smul]
    exact bot_le
  have hd : Continuous (fun M : Bilinear n => symplecticDensity M) := by
    unfold symplecticDensity
    apply Continuous.sqrt
    apply Continuous.abs
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    apply continuous_finsetSum
    intro σ _
    apply Continuous.mul continuous_const
    apply continuous_finsetProd
    intro i _
    exact (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  have hρ : ContinuousOn (fun z => symplecticDensity (A c z)) K :=
    hd.comp_continuousOn ((hA.1 c).1.continuousOn.mono hs)
  obtain ⟨z₀,hz₀,hmin⟩ := hk.exists_isMinOn hn hρ
  let L := ENNReal.ofReal (symplecticDensity (A c z₀))
  have hL : L ≠ 0 := (ENNReal.ofReal_pos.mpr
    (kahlerGradientIn_spec (((hA.1 c).2.2 z₀ (hs hz₀)).2.2.1)
      (0 : Coord n →L[ℝ] ℝ)).1).ne'
  refine ⟨L⁻¹, ENNReal.inv_ne_top.mpr hL, Measure.le_iff.mpr ?_⟩
  intro S hS
  have hc : ContinuousOn c.param K := fun z hz =>
    (c.hol z (hs hz)).continuousAt.continuousWithinAt
  have hm := hc.aemeasurable hk.measurableSet (μ := chartLebesgue n)
  rw [smul_apply, smul_eq_mul, Measure.map_apply_of_aemeasurable hm hS,
    Measure.restrict_apply' hk.measurableSet]
  have hlo : L * chartLebesgue n (c.param ⁻¹' S ∩ K) ≤ kahlerVolume A S := by
    calc
      _ = ∫⁻ _ in c.param ⁻¹' S ∩ K, L ∂chartLebesgue n := by simp
      _ ≤ ∫⁻ z in c.param ⁻¹' S ∩ K,
          ENNReal.ofReal (symplecticDensity (A c z)) ∂chartLebesgue n := by
        apply lintegral_mono_ae
        have hmem : ∀ᵐ z ∂(chartLebesgue n).restrict (c.param ⁻¹' S ∩ K), z ∈ K :=
          ae_mono (Measure.restrict_mono inter_subset_right (le_refl (chartLebesgue n)))
            (ae_restrict_mem hk.measurableSet)
        filter_upwards [hmem] with z hz
        exact ENNReal.ofReal_le_ofReal (hmin hz)
      _ ≤ kahlerVolume A (S ∩ c.param '' c.dom) := by
        rw [volume_in_chart hA c (hS.inter c.openImage.measurableSet) inter_subset_right]
        apply lintegral_mono_set
        exact fun z hz => ⟨hs hz.2, hz.1, z, hs hz.2, rfl⟩
      _ ≤ _ := measure_mono inter_subset_left
  calc
    _ = L⁻¹ * (L * chartLebesgue n (c.param ⁻¹' S ∩ K)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hL ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := mul_le_mul_right hlo _

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

lemma scalarLimitMemLp (hA : Kahler A) (v : Scalar n Y) :
    MemLp v.val 2 (kahlerVolume A) := by
  let : IsFiniteMeasure (kahlerVolume A) := volume_finite hA
  exact v.property.1.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Strong L² convergence for the Kähler volume implies strong L²
convergence for ordinary Lebesgue measure on each compact chart set. -/
lemma scalarLocalL2 (hA : Kahler A) (v : ℕ → Scalar n Y) (f : Y → ℝ)
    (hf : MemLp f 2 (kahlerVolume A))
    (ht : Tendsto (fun i => eLpNorm ((v i).val - f) 2 (kahlerVolume A)) atTop (𝓝 0))
    (c : Patch n Y) {K : Set (Coord n)} (hk : IsCompact K) (hs : K ⊆ c.dom) :
    MemLp (f ∘ c.param) 2 ((chartLebesgue n).restrict K) ∧
    (∀ i, MemLp ((v i).val ∘ c.param) 2 ((chartLebesgue n).restrict K)) ∧
    Tendsto (fun i => eLpNorm ((v i).val ∘ c.param - f ∘ c.param) 2
      ((chartLebesgue n).restrict K)) atTop (𝓝 0) := by
  let ν := (chartLebesgue n).restrict K
  have hc : ContinuousOn c.param K := fun z hz =>
    (c.hol z (hs hz)).continuousAt.continuousWithinAt
  have hm : AEMeasurable c.param ν := hc.aemeasurable hk.measurableSet
  obtain ⟨C,hC,hμ⟩ := compactParamMeasure hA c hk hs
  have hp {g : Y → ℝ} (hg : MemLp g 2 (kahlerVolume A)) :
      MemLp g 2 (Measure.map c.param ν) :=
    (hg.smul_measure hC).mono_measure hμ
  have hv (i : ℕ) := hp (scalarLimitMemLp hA (v i))
  refine ⟨(hp hf).comp_of_map hm, fun i => (hv i).comp_of_map hm, ?_⟩
  have hct : C ^ (1 / (2 : ℝ≥0∞)).toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC
  have ht' := ENNReal.Tendsto.const_mul ht (.inr hct)
  rw [mul_zero] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ => bot_le) ?_
  intro i
  change eLpNorm (((v i).val - f) ∘ c.param) 2 ν ≤ _
  rw [← eLpNorm_map_measure ((hv i).sub (hp hf)).aestronglyMeasurable hm]
  exact (eLpNorm_mono_measure _ hμ).trans (eLpNorm_smul_measure_le _ _ _ _)

/-- A single global L² representative supplies locally integrable
potentials in every chart. Compactly supported test integrals converge
along the original sequence. -/
theorem scalarLocalLimit (hA : Kahler A) (v : ℕ → Scalar n Y) (f : Y → ℝ)
    (hf : MemLp f 2 (kahlerVolume A))
    (ht : Tendsto (fun i => eLpNorm ((v i).val - f) 2 (kahlerVolume A)) atTop (𝓝 0))
    (c : Patch n Y) :
    LocallyIntegrableOn (f ∘ c.param) c.dom (chartLebesgue n) ∧
    ∀ ψ : Coord n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ c.dom →
      Tendsto (fun i => ∫ z, ψ z * (v i).val (c.param z) ∂chartLebesgue n) atTop
        (𝓝 (∫ z, ψ z * f (c.param z) ∂chartLebesgue n)) := by
  constructor
  · refine (locallyIntegrableOn_iff c.openDom.isLocallyClosed).mpr ?_
    intro K hs hk
    let : IsFiniteMeasure ((chartLebesgue n).restrict K) :=
      isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
    exact (scalarLocalL2 hA v f hf ht c hk hs).1.integrable (by norm_num)
  intro ψ hψ hk hs
  obtain ⟨hg,hv,ht'⟩ := scalarLocalL2 hA v f hf ht c hk hs
  have hh : MemLp ψ 2 ((chartLebesgue n).restrict (tsupport ψ)) :=
    hψ.continuous.memLp_of_hasCompactSupport hk
  have he (u : Y → ℝ) : (∫ z, ψ z * u (c.param z) ∂chartLebesgue n) =
      ∫ z in tsupport ψ, ψ z * u (c.param z) ∂chartLebesgue n := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  simp only [he]
  exact pair_limit hv hg hh ht'

/-- Completion in the global Hilbert space precedes passage to any
chart, with no connectedness or normalization hypothesis. -/
theorem cauchyScalarLocalLimit (hA : Kahler A) (v : ℕ → Scalar n Y)
    (hc : CauchySeq (fun i => (scalarLimitMemLp hA (v i)).toLp (v i).val)) :
    ∃ f : Y → ℝ, MemLp f 2 (kahlerVolume A) ∧
      Tendsto (fun i => eLpNorm ((v i).val - f) 2 (kahlerVolume A)) atTop (𝓝 0) ∧
      ∀ c : Patch n Y, LocallyIntegrableOn (f ∘ c.param) c.dom (chartLebesgue n) ∧
        ∀ ψ : Coord n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ c.dom →
          Tendsto (fun i => ∫ z, ψ z * (v i).val (c.param z) ∂chartLebesgue n) atTop
            (𝓝 (∫ z, ψ z * f (c.param z) ∂chartLebesgue n)) := by
  obtain ⟨F,hF⟩ := cauchySeq_tendsto_of_complete hc
  have ht : Tendsto (fun i => eLpNorm ((v i).val - (F : Y → ℝ)) 2 (kahlerVolume A)) atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm
      (fun i => (scalarLimitMemLp hA (v i)).toLp (v i).val) F (Lp.memLp F)
      (fi := atTop)).mp (by simpa using hF)
    apply h.congr'
    filter_upwards with i
    exact eLpNorm_congr_ae ((scalarLimitMemLp hA (v i)).coeFn_toLp.sub
      (Filter.EventuallyEq.refl _ _))
  exact ⟨F,Lp.memLp F,ht,scalarLocalLimit hA v F (Lp.memLp F) ht⟩

end ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
