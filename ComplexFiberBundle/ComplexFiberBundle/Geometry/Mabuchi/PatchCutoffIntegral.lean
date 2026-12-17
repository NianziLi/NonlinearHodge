import ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeCharts
import ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeComparison
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Metric Filter Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.Orbit

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u v w : Y → ℝ}


open MeasureTheory IntegralTransport KahlerVolumeOrientation VolumeComparison
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open scoped Classical
open private weight_meas from ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeCharts

/-- The real-coordinate Lebesgue measure in complex coordinates. -/
abbrev coordHaar (n : ℕ) : Measure (Coord n) :=
  (volume : Measure (RealCoord n)).map (realFrame n)

theorem coordHaar_isAddHaarMeasure (n : ℕ) : (coordHaar n).IsAddHaarMeasure := by
  unfold coordHaar
  infer_instance

theorem patch_param_measurable (c : Patch n Y) : Measurable c.param := by
  have he : c.param = (c.param ∘ complexify) ∘ (realFrame n).symm := by
    funext z
    change c.param z = c.param (realFrame n ((realFrame n).symm z))
    rw [(realFrame n).apply_symm_apply]
  rw [he]
  exact c.meas.comp (realFrame n).symm.continuous.measurable

theorem patch_measurable_preimage (c : Patch n Y) (D : Set (Coord n)) (hD : IsOpen D)
    (_hd : D ⊆ c.dom) (F : Set Y) (hF : MeasurableSet F) :
    MeasurableSet {z ∈ D | c.param z ∈ F} :=
  hD.measurableSet.inter (patch_param_measurable c hF)

variable [CompactSpace Y]

theorem patch_cutoff (c : Patch n Y) {D : Set (Coord n)}
    (hD : IsOpen D) (hd : D ⊆ c.dom) {χ : Y → ℝ}
    (hc : Continuous χ) (hn : ∀ y, 0 ≤ χ y) (hs : tsupport χ ⊆ c.param '' D) :
    ∃ φ : Coord n → ℝ, Continuous φ ∧ (∀ z, 0 ≤ φ z) ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ D ∧ ∀ z ∈ D, φ z = χ (c.param z) := by
  let φ := D.indicator (χ ∘ c.param)
  let K := recover c '' tsupport χ
  have hK : IsCompact K := by
    apply (isClosed_tsupport χ).isCompact.image_of_continuousOn
    intro y hy
    obtain ⟨z,hz,rfl⟩ := hs hy
    exact (recover_spec c z (hd hz)).2.continuousAt.continuousWithinAt
  have hsub : K ⊆ D := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := hs hy
    rwa [(recover_spec c z (hd hz)).1]
  have he (z : Coord n) (hz : z ∈ D) : φ z = χ (c.param z) :=
    indicator_of_mem hz _
  have hsup : tsupport φ ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro z hz
    change φ z ≠ 0 at hz
    by_cases h : z ∈ D
    · rw [he z h] at hz
      exact ⟨c.param z,subset_tsupport χ hz,(recover_spec c z (hd h)).1⟩
    · exact (hz (indicator_of_notMem h _)).elim
  refine ⟨φ,continuous_iff_continuousAt.mpr ?_,?_,
    hK.of_isClosed_subset (isClosed_tsupport φ) hsup,hsup.trans hsub,he⟩
  · intro z
    by_cases hz : z ∈ D
    · apply (hc.continuousAt.comp (c.hol z (hd hz)).continuousAt).congr
      exact (hD.eventually_mem hz).mono fun t ht => (he t ht).symm
    · have h : z ∉ tsupport φ := fun hz' => hz (hsub (hsup hz'))
      apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds h] with y hy
      exact (notMem_tsupport_iff_eventuallyEq.mp hy).self_of_nhds.symm
  · intro z
    by_cases hz : z ∈ D
    · rw [he z hz]
      exact hn _
    · exact le_of_eq (indicator_of_notMem hz _).symm

variable [BorelSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

omit [CompactSpace Y] in
theorem patch_integral_aux (c : Patch n Y) {D : Set (Coord n)}
    (hD : IsOpen D) (hd : D ⊆ c.dom) {χ : Y → ℝ}
    (hc : Continuous χ) (hs : tsupport χ ⊆ c.param '' D)
    (A : Forms n Y) (ha : Kahler A) (F : Set Y) (hF : MeasurableSet F) :
    (∫ y in F, χ y ∂volumeOf A) =
      ∫ z in D, χ (c.param z) *
        (if c.param z ∈ F then volumeCoefficient (A c z) else 0) ∂coordHaar n := by
  have hoff (y : Y) (hy : y ∉ c.param '' D) : F.indicator χ y = 0 := by
    have h : χ y = 0 := by
      by_contra hn
      exact hy (hs (subset_tsupport χ hn))
    by_cases h' : y ∈ F
    · rw [indicator_of_mem h',h]
    · rw [indicator_of_notMem h']
  have hchart (y : Y) (hy : y ∉ chartSet c) : F.indicator χ y = 0 :=
    hoff y (fun h => hy (image_mono hd h))
  have hmeas : Measurable (F.indicator χ) := hc.measurable.indicator hF
  have hsub : (realFrame n) ⁻¹' D ⊆ realDom c := preimage_mono hd
  have hD' := hD.measurableSet.preimage (realFrame n).continuous.measurable
  have hemb : Topology.IsClosedEmbedding (realFrame n) := (realFrame n).toHomeomorph.isClosedEmbedding
  rw [volumeOf_eq_dV ha,← integral_indicator hF,
    ← supportIntegral (S := chartSet c) (dV A) _ c.openImage.measurableSet hchart,dv_restrict ha c,
    chartVolume,integral_map c.meas.aemeasurable hmeas.aestronglyMeasurable,
    coordHaar,hemb.setIntegral_map]
  let b := fun x : RealCoord n => ENNReal.ofReal (volumeCoefficient (A c (realFrame n x)))
  change (∫ x, F.indicator χ (paramR c x) ∂((volume.restrict (realDom c)).withDensity b)) = _
  calc
    _ = ∫ x in realDom c, (b x).toReal • F.indicator χ (paramR c x) := by
      apply integral_withDensity_eq_integral_toReal_smul
      · exact weight_meas ha c
      · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    _ = ∫ x in (realFrame n) ⁻¹' D, (b x).toReal • F.indicator χ (paramR c x) := by
      apply integralSubset volume _ (domOpen c).measurableSet hD' hsub
      intro x hx hnx
      have hn : paramR c x ∉ c.param '' D := by
        rintro ⟨z,hz,he⟩
        have eq : z = realFrame n x :=
          (recover_spec c z (hd hz)).1.symm.trans
            ((congrArg (recover c) he).trans (recover_spec c _ hx).1)
        apply hnx
        change realFrame n x ∈ D
        rwa [← eq]
      rw [hoff _ hn,smul_zero]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hD'] with x hx
      let z := realFrame n x
      obtain ⟨ha',hj,hp,_⟩ := (ha.1 c).2.2 z (hd hx)
      have hpos := positiveVolumeCoefficient (A c z) ha' hj hp
      change (ENNReal.ofReal (volumeCoefficient (A c z))).toReal • F.indicator χ (c.param z) =
        χ (c.param z) * (if c.param z ∈ F then volumeCoefficient (A c z) else 0)
      rw [ENNReal.toReal_ofReal hpos.le,smul_eq_mul,mul_comm]
      by_cases h : c.param z ∈ F
      · rw [indicator_of_mem h,ite_eq_left h]
      · rw [indicator_of_notMem h,ite_eq_right h,mul_zero,zero_mul]

/-- The same cutoff and the same coordinate Haar measure work for every
Kähler volume and for every measurable part of the manifold. -/
theorem patch_cutoff_integral (c : Patch n Y) {D : Set (Coord n)}
    (hD : IsOpen D) (hd : D ⊆ c.dom) {χ : Y → ℝ}
    (hc : Continuous χ) (hn : ∀ y, 0 ≤ χ y) (hs : tsupport χ ⊆ c.param '' D) :
    ∃ φ : Coord n → ℝ, Continuous φ ∧ (∀ z, 0 ≤ φ z) ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ D ∧ (∀ z ∈ D, φ z = χ (c.param z)) ∧
      ∀ (A : Forms n Y), Kahler A → ∀ F : Set Y, MeasurableSet F →
        (∫ y in F, χ y ∂volumeOf A) =
          ∫ z in D, φ z *
            (if c.param z ∈ F then volumeCoefficient (A c z) else 0) ∂coordHaar n := by
  obtain ⟨φ,hφ,hpos,hk,hsub,he⟩ := patch_cutoff c hD hd hc hn hs
  refine ⟨φ,hφ,hpos,hk,hsub,he,?_⟩
  intro A ha F hF
  rw [patch_integral_aux c hD hd hc hs A ha F hF]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
  rw [he z hz]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
