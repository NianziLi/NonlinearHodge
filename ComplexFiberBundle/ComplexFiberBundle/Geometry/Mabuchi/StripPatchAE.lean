import ComplexFiberBundle.Geometry.Mabuchi.StripApproximationData
import ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeComparison
import Mathlib.Analysis.Calculus.Rademacher

noncomputable section
open Set Filter Metric Topology MeasureTheory
open scoped Manifold ContDiff NNReal
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
open IntegralTransport Orbit VolumeComparison
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [T2Space Y] [CompactSpace Y] [BorelSpace Y]
    [IsManifold 𝓘(ℂ,Coord n) ∞ Y] {Ω : Forms n Y}

private theorem local_derivative_ae (ξ : Measure (Coord n)) [ξ.IsAddHaarMeasure]
    (f : StripPoint n → ℝ) {K : Set (Coord n)} (hK : IsCompact K)
    (hreg : ∀ z ∈ K, ∃ r > (0:ℝ), ∃ L : ℝ≥0, LipschitzOnWith L
      (fderiv ℝ f) (Ioo (0:ℝ) 1 ×ˢ ball z r)) :
    ∀ᵐ p ∂(volume : Measure ℝ).prod ξ, p.1 ∈ Ioo (0:ℝ) 1 → p.2 ∈ K →
      DifferentiableAt ℝ (fderiv ℝ f) p := by
  classical
  choose r hr L hL using fun z : K => hreg z z.property
  let U := fun z : K => ball z.val (r z)
  obtain ⟨J,hJ⟩ := hK.elim_finite_subcover U (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩)
  have h : ∀ᵐ p ∂(volume : Measure ℝ).prod ξ, ∀ z : J,
      p ∈ Ioo (0:ℝ) 1 ×ˢ U z.val → DifferentiableAt ℝ (fderiv ℝ f) p := by
    refine ae_all_iff.mpr ?_
    intro z
    filter_upwards [(hL z.val).ae_differentiableWithinAt_of_mem
      (μ := (volume : Measure ℝ).prod ξ)] with p hp hm
    exact (hp hm).differentiableAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds hm)
  filter_upwards [h] with p hp ht hz
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hJ hz)
  obtain ⟨hj,hz⟩ := mem_iUnion.mp hz
  exact hp ⟨z,hj⟩ ⟨ht,hz⟩

private theorem endpoint_ae (ξ : Measure (Coord n)) [ξ.IsAddHaarMeasure]
    {P : StripPoint n → Prop}
    (hP : ∀ᵐ p ∂(volume : Measure ℝ).prod ξ, p.1 ∈ Ioo (0:ℝ) 1 → P p) :
    ∀ᵐ p ∂((volume.restrict (Ioc (0:ℝ) 1) + Measure.dirac 0 + Measure.dirac 1).prod ξ),
      endTime p.1 ∨ P p := by
  have hatom (t : ℝ) (ht : endTime t) :
      ∀ᵐ p ∂(Measure.dirac t).prod ξ, endTime p.1 ∨ P p := by
    have h₁ : ∀ᵐ s ∂Measure.dirac t, endTime s := by
      rw [ae_dirac_eq]
      exact ht
    have h₂ : ∀ᵐ p ∂(Measure.dirac t).prod ξ, endTime p.1 :=
      Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually h₁
    exact h₂.mono fun _ h => Or.inl h
  rw [Measure.add_prod,Measure.add_prod,ae_add_measure_iff,ae_add_measure_iff]
  refine ⟨⟨?_,hatom 0 (.inl rfl)⟩,hatom 1 (.inr rfl)⟩
  have ht : ∀ᵐ p ∂(volume.restrict (Ioc (0:ℝ) 1)).prod ξ, p.1 ∈ Ioc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_restrict_mem measurableSet_Ioc)
  have hle : (volume.restrict (Ioc (0:ℝ) 1)).prod ξ ≤ (volume : Measure ℝ).prod ξ :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  filter_upwards [ht,ae_mono hle hP] with p hp h
  rcases hp.2.eq_or_lt with he|hl
  · exact .inl (.inr he)
  · exact .inr (h ⟨hp.1,hl⟩)

omit [CompactSpace Y] [T2Space Y] in
private theorem reader_ac (hΩ : Kahler Ω) (c : Patch n Y) {S : Set Y} (hs : S ⊆ chartSet c) :
    AEMeasurable (reader c) ((volumeOf Ω).restrict S) ∧
    ((volumeOf Ω).restrict S).map (reader c) ≪
      (volume : Measure (RealCoord n)).map (realAxes n) := by
  have hle : (volumeOf Ω).restrict S ≤ chartVolume Ω c := by
    rw [volumeOf_eq_dV hΩ,← dv_restrict hΩ]
    exact Measure.restrict_mono hs le_rfl
  have hr : AEMeasurable (reader c) (chartVolume Ω c) := by
    have h : ContinuousOn (reader c) (chartSet c) :=
      fun _ hy => (readSpec c hy).2.2.continuousAt.continuousWithinAt
    rw [← dv_restrict hΩ]
    exact h.aemeasurable c.openImage.measurableSet
  have hcoord : coordinateVolume Ω c ≪
      (volume : Measure (RealCoord n)).restrict ((realAxes n) ⁻¹' c.dom) :=
    withDensity_absolutelyContinuous _ _
  have he : (chartVolume Ω c).map (reader c) =
      (coordinateVolume Ω c).map (realAxes n) := by
    rw [chartVolume,AEMeasurable.map_map_of_aemeasurable (f := c.param ∘ complexify)
      (g := reader c) (μ := coordinateVolume Ω c) hr c.meas.aemeasurable]
    refine Measure.map_congr ?_
    filter_upwards [(ae_restrict_mem ((realAxes n).continuous.measurable
      c.openDom.measurableSet)).filter_mono hcoord.ae_le] with z hz
    exact (Classical.choose_spec (patchInverse c)).1 _ hz
  refine ⟨hr.mono_measure hle,Measure.AbsolutelyContinuous.mk ?_⟩
  intro T hT hnull
  apply le_antisymm _ bot_le
  refine (Measure.map_mono_of_aemeasurable hle hr T).trans ?_
  rw [he,Measure.map_apply (realAxes n).continuous.measurable hT]
  rw [Measure.map_apply (realAxes n).continuous.measurable hT] at hnull
  exact le_of_eq (hcoord (Measure.absolutelyContinuous_restrict hnull))

theorem strip_patch_ae (hΩ : Kahler Ω) (c : Patch n Y) {K : Set (Coord n)}
    (hK : IsCompact K) (hsub : K ⊆ c.dom) {η : Y → ℝ} (hη : tsupport η ⊆ c.param '' K)
    {U : ℝ → Y → ℝ}
    (hreg : ∀ z ∈ K, ∃ r > (0:ℝ), ∃ L : ℝ≥0, LipschitzOnWith L
      (fderiv ℝ (localPath c U)) (Ioo (0:ℝ) 1 ×ˢ ball z r)) :
    ∀ᵐ p ∂((volume.restrict (Ioc (0:ℝ) 1) + Measure.dirac 0 + Measure.dirac 1).prod
      ((volumeOf Ω).restrict (tsupport η))),
      p.1 ∈ Icc (0:ℝ) 1 ∧ ∃ z ∈ K, c.param z = p.2 ∧
        (endTime p.1 ∨ DifferentiableAt ℝ (fderiv ℝ (localPath c U)) (p.1,z)) := by
  let θ := volume.restrict (Ioc (0:ℝ) 1) + Measure.dirac 0 + Measure.dirac 1
  let μ := (volumeOf Ω).restrict (tsupport η)
  let ξ := (volume : Measure (RealCoord n)).map (realAxes n)
  let _ := Orbit.volume_finite hΩ
  obtain ⟨hr,hac⟩ := reader_ac hΩ c (hη.trans (image_mono hsub))
  have hprod : (θ.prod μ).map (Prod.map id (reader c)) ≪ θ.prod ξ := by
    rw [← Measure.map_prod_map_of_aemeasurable θ μ aemeasurable_id hr,Measure.map_id]
    exact Measure.AbsolutelyContinuous.prod (Measure.AbsolutelyContinuous.refl _) hac
  have hmap : AEMeasurable (Prod.map (id : ℝ → ℝ) (reader c)) (θ.prod μ) :=
    aemeasurable_id.prodMap hr
  have hg := endpoint_ae ξ (P := fun p => p.2 ∈ K →
      DifferentiableAt ℝ (fderiv ℝ (localPath c U)) p)
    (local_derivative_ae ξ (localPath c U) hK hreg)
  have hs : ∀ᵐ p ∂θ.prod μ, p.2 ∈ tsupport η :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
      (ae_restrict_mem (isClosed_tsupport η).measurableSet)
  have ht : ∀ᵐ t ∂θ, t ∈ Icc (0:ℝ) 1 := by
    unfold θ
    rw [ae_add_measure_iff,ae_add_measure_iff,ae_dirac_eq,ae_dirac_eq]
    exact ⟨⟨(ae_restrict_mem measurableSet_Ioc).mono fun _ h => ⟨h.1.le,h.2⟩,
      left_mem_Icc.mpr zero_le_one⟩,right_mem_Icc.mpr zero_le_one⟩
  have htt : ∀ᵐ p ∂θ.prod μ, p.1 ∈ Icc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually ht
  filter_upwards [hs,ae_of_ae_map hmap (hg.filter_mono hprod.ae_le),htt] with p hp h htime
  obtain ⟨z,hz,he⟩ := hη hp
  have hrz : reader c p.2 = z := by
    rw [← he]
    exact (Classical.choose_spec (patchInverse c)).1 _ (hsub hz)
  refine ⟨htime,z,hz,he,?_⟩
  rcases h with ht|hd
  · exact .inl ht
  · change reader c p.2 ∈ K →
      DifferentiableAt ℝ (fderiv ℝ (localPath c U)) (p.1,reader c p.2) at hd
    rw [hrz] at hd
    exact .inr (hd hz)

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
