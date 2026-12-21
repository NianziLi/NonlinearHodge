import NonlinearBKNMorphism.Analysis.HarmonicMaps.CompactTestInChart
import NonlinearBKNMorphism.Analysis.HarmonicMaps.CompactTestSummation
import NonlinearBKNMorphism.Analysis.HarmonicMaps.VolumeIntegralTransfer
import NonlinearBKNMorphism.Analysis.HarmonicMaps.LiftedMetricAndVolume
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatDivergenceTest
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatEnergyBalance

/-! Vanishing of a one-signed divergence on a compact Riemannian manifold.
The coordinate divergence need not be assumed independent of the chart. -/
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (chartD)
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Siu

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    {g : X → Bil E}

def chartFlux (g : X → Bil E) (x : X) (J : E → E)
    (i : Fin (Module.finrank ℝ E)) (p : E × ℝ) : ℝ :=
  volumeDensityInChart g x p.1 * (Module.finBasis ℝ E).coord i (J p.1)

def chartDiv (g : X → Bil E) (x : X) (J : E → E) (z : E) : ℝ :=
  ∑ i, fderiv ℝ (chartFlux g x J i) (z,0) (Module.finBasis ℝ E i,0)

private lemma chart_metric_smooth (hg : IsSmoothRiemannianMetric E g)
    {x : X} {z : E} (hz : z ∈ (chartAt E x).target) :
    ContDiffAt ℝ ∞ (metricInChart g x) z := by
  have h := metricInChart_smooth hg x _ ((chartAt E x).map_target hz)
  rwa [(chartAt E x).right_inv hz] at h

private lemma chart_metric_inv (hg : IsSmoothRiemannianMetric E g)
    {x : X} {z : E} (hz : z ∈ (chartAt E x).target) :
    (metricInChart g x z).IsInvertible := by
  have h := metricInChart_isInvertible g hg.2.1 ((chartAt E x).map_target hz)
  rwa [(chartAt E x).right_inv hz] at h

private lemma flux_smooth (hg : IsSmoothRiemannianMetric E g) {x : X} {J : E → E}
    {z : E} (hz : z ∈ (chartAt E x).target) (hJ : ContDiffAt ℝ ∞ J z)
    (i : Fin (Module.finrank ℝ E)) :
    ContDiffAt ℝ ∞ (chartFlux g x J i) (z,0) := by
  have hρ : ContDiffAt ℝ ∞ (volumeDensityInChart g x) z :=
    (chartVolumeDensity_smooth ((sourceOfMetric hg x).hs z hz)
      (chart_positive hg.2.1 x hz)).comp z (chart_metric_smooth hg hz)
  have hc := ((Module.finBasis ℝ E).coord i).toContinuousLinearMap.contDiff (n:=∞)
  exact (hρ.comp (z,(0:ℝ)) contDiffAt_fst).mul
    (hc.contDiffAt.comp (z,(0:ℝ)) (hJ.comp (z,(0:ℝ)) contDiffAt_fst))

private lemma div_continuousAt (hg : IsSmoothRiemannianMetric E g) {x : X} {J : E → E}
    {z : E} (hz : z ∈ (chartAt E x).target) (hJ : ContDiffAt ℝ ∞ J z) :
    ContinuousAt (chartDiv g x J) z := by
  unfold chartDiv
  refine (show ContDiffAt ℝ ∞ _ z from ContDiffAt.sum ?_).continuousAt
  intro i _
  have hd := ((flux_smooth hg hz hJ i).fderiv_right (m:=∞) (by simp))
  have hc : ContDiffAt ℝ ∞ (fun u : E => (u,(0:ℝ))) z :=
    contDiffAt_id.prodMk contDiffAt_const
  exact (hd.comp z hc).clm_apply contDiffAt_const

variable [CompactSpace X] [T2Space X]

section Test
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure X}

/-- The integral of the test differential on the global vector field is
nonpositive. Equality forces vanishing in the part seen by the test. -/
private theorem test_divergence (hg : IsSmoothRiemannianMetric E g)
    (hν : IsRiemannianVolume ν g) (V : X → E) (x : X) (J : E → E)
    (hJ : ∀ z ∈ (chartAt E x).target, ContDiffAt ℝ ∞ J z)
    (hV : ∀ z ∈ (chartAt E x).target, chartD x z (J z) = V ((chartAt E x).symm z))
    (hpos : ∀ z ∈ (chartAt E x).target, 0 ≤ chartDiv g x J z)
    (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (hs : tsupport f ⊆ (chartAt E x).source) (hf' : ∀ y, 0 ≤ f y) :
    Integrable (testPairing V f) ν ∧ (∫ s, testPairing V f s ∂ν) ≤ 0 ∧
    ((∫ s, testPairing V f s ∂ν) = 0 → ∀ z ∈ (chartAt E x).target,
      0 < f ((chartAt E x).symm z) → chartDiv g x J z = 0) := by
  let c := chartAt E x
  obtain ⟨χ,hχ,hk,hsub,hχe⟩ := compactTestInChart x f hf hs
  have hh : tsupport χ ⊆ c.target := by
    intro z hz
    obtain ⟨s,hs',rfl⟩ := hsub hz
    exact c.map_source (hs hs')
  let μ := (Module.finBasis ℝ E).addHaar
  let ρ := volumeDensityInChart g x
  let w := fun z => χ z * chartDiv g x J z
  let q := fun z => ρ z * fderiv ℝ χ z (J z)
  have ht : Integrable w μ ∧ Integrable q μ ∧
      (∫ z, w z ∂μ) = -(∫ z, q z ∂μ) :=
    test_density_divergence 0 χ hχ hk ρ (fun p => J p.1)
      (fun z hz => flux_smooth hg (hh hz) (hJ z (hh hz)))
  have he := volumeIntegralTransfer hg hν x (testPairing V f) q
    (fun s h => testPairing_zero _ _ (fun hs' => h (hs hs')))
    (fun z h => by
      have hz : z ∉ tsupport χ := fun hz => h (hh hz)
      simp [q,fderiv_of_notMem_tsupport ℝ hz])
    (fun z hz => by
      unfold q
      rw [testPairing_inChart V f hf x hz χ hχe (hV z hz)]) ht.2.1
  have hw : 0 ≤ w := by
    intro z
    by_cases hz : z ∈ tsupport χ
    · exact mul_nonneg (by rw [hχe z (hh hz)]; exact hf' _) (hpos z (hh hz))
    · simp [w,image_eq_zero_of_notMem_tsupport hz]
  have hint : (∫ z, w z ∂μ) = -(∫ s, testPairing V f s ∂ν) := by rw [he.2,ht.2.2]
  refine ⟨he.1,neg_nonneg.mp (hint ▸ integral_nonneg hw),?_⟩
  intro h0 z hz hfz
  rw [h0,neg_zero] at hint
  have hae : w =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hw ht.1).mp hint
  have hc : ContinuousAt w z := hχ.continuous.continuousAt.mul
    (div_continuousAt hg hz (hJ z hz))
  have hz' : w z = 0 := by
    by_contra hn
    have hm : μ {y | w y ≠ 0} = 0 := ae_iff.mp hae
    have ho : {y | w y ≠ 0} ∈ 𝓝 z :=
      hc.eventually (isOpen_ne_fun continuous_id continuous_const |>.eventually_mem hn)
    obtain ⟨U,hU,hu,hzU⟩ := mem_nhds_iff.mp ho
    exact ((hu.measure_pos μ ⟨z,hzU⟩).trans_le (measure_mono hU)).ne' hm
  have hp : 0 < χ z := (hχe z hz).symm ▸ hfz
  exact (mul_eq_zero.mp hz').resolve_left hp.ne'

end Test

/-- A divergence of fixed sign vanishes in every chart. For a prescribed
chart and point we exclude that point from the other members of the cover. -/
theorem chartDiv_zero [SecondCountableTopology X] (hg : IsSmoothRiemannianMetric E g)
    (V : X → E) (J : X → E → E)
    (hJ : ∀ x, ∀ z ∈ (chartAt E x).target, ContDiffAt ℝ ∞ (J x) z)
    (hV : ∀ x, ∀ z ∈ (chartAt E x).target, chartD x z (J x z) = V ((chartAt E x).symm z))
    (hpos : ∀ x, ∀ z ∈ (chartAt E x).target, 0 ≤ chartDiv g x (J x) z)
    (x : X) (z : E) (hz : z ∈ (chartAt E x).target) :
    chartDiv g x (J x) z = 0 := by
  classical
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨ν,hν⟩ := riemannianVolume g
  let y := (chartAt E x).symm z
  let j : X → X := fun s => if s = y then x else s
  let U : X → Set X := fun s => (chartAt E (j s)).source ∩ {t | t = y → s = y}
  have hu (s : X) : U s ∈ 𝓝 s := by
    apply inter_mem
    · by_cases h : s = y
      · rw [show j s = x by simp [j,h],h]
        exact (chartAt E x).open_source.mem_nhds ((chartAt E x).map_target hz)
      · rw [show j s = s by simp [j,h]]
        exact chart_source_mem_nhds _ _
    · by_cases h : s = y
      · exact Eventually.of_forall fun _ _ => h
      · exact (isOpen_ne_fun continuous_id continuous_const |>.eventually_mem h).mono
          fun _ hk h' => (hk h').elim
  obtain ⟨ι,B,hB⟩ := SmoothBumpCovering.exists_isSubordinate 𝓘(ℝ,E)
    (U:=U) isClosed_univ (fun s _ => hu s)
  let : Fintype ι := B.fintype
  let ρ := B.toSmoothPartitionOfUnity
  have hρ (s : X) : ∑ i, ρ i s = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ s)
  have ht (i : ι) := test_divergence hg hν V (j (B.c i)) _ (hJ _) (hV _) (hpos _)
    (ρ i) (ρ i).contMDiff ((hB.toSmoothPartitionOfUnity i).trans inter_subset_left)
    (ρ.nonneg i)
  have hj : (fun s : X => ∑ i, testPairing V (ρ i) s) = 0 := by
    funext s
    let c := chartAt E s
    let A := fun i => (ρ i) ∘ c.symm
    have he : (fun w => ∑ i, A i w) = (fun _ => (1:ℝ)) := funext fun w => hρ (c.symm w)
    have hm := c.map_source (mem_chart_source E s)
    have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm (c s) :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hm)
    have hd : ∀ i ∈ Finset.univ, DifferentiableAt ℝ (A i) (c s) :=
      fun i _ => (contMDiffAt_iff_contDiffAt.mp
        (((ρ i).contMDiff _).comp _ hc)).differentiableAt (by simp)
    change ∑ i, fderiv ℝ (A i) (c s) (V s) = 0
    rw [← sum_apply,← fderiv_fun_sum hd,he]
    simp
  have hsum : ∑ i, (∫ s, testPairing V (ρ i) s ∂ν) = 0 := by
    rw [← integral_finsetSum _ (fun i _ => (ht i).1),hj]
    simp
  obtain ⟨i,hi⟩ : ∃ i, 0 < ρ i y := by
    by_contra! h
    have hw := Finset.sum_nonpos (s:=Finset.univ) (fun i _ => h i)
    rw [hρ y] at hw
    exact zero_lt_one.not_ge hw
  have hc : B.c i = y :=
    (hB.toSmoothPartitionOfUnity i (subset_tsupport (ρ i) hi.ne')).2 rfl
  have ht' := (ht i).2.2 ((Finset.sum_eq_zero_iff_of_nonpos
    (fun k _ => (ht k).2.1)).mp hsum i (Finset.mem_univ _))
  rw [show j (B.c i) = x by simp [j,hc]] at ht'
  exact ht' z hz hi


section Forms

omit [FiniteDimensional ℝ E] in
private lemma dual_pair {G : Bil E} (hi : G.IsInvertible) (a : E →L[ℝ] ℝ) :
    G (G.inverse a) = a := by
  obtain ⟨e,rfl⟩ := hi
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply a

/- Pointwise duality between a chart covector and the corresponding
vector with raised index. -/
omit [CompactSpace X] [T2Space X] in
private lemma dual_change (hg : IsSmoothRiemannianMetric E g) (x : X) {z : E}
    (hz : z ∈ (chartAt E x).target) (a : E →L[ℝ] ℝ) :
    chartD x z ((metricInChart g x z).inverse (a.comp (chartD x z))) =
      (g ((chartAt E x).symm z)).inverse a := by
  let r := (chartAt E x).symm z
  have hr : r ∈ (chartAt E x).source := (chartAt E x).map_target hz
  have hd : chartD x z = tangentCoordChange 𝓘(ℝ,E) x r r := by
    have h := (chartChange_hasFDerivAt hr (mem_chart_source E r)).fderiv
    rw [(chartAt E x).right_inv hz] at h
    exact h
  have hs : Function.Surjective (chartD x z) := by
    rw [hd]
    exact (chartTransition_leftInverse (mem_chart_source E r) hr).surjective
  have hi : (g r).IsInvertible := by
    obtain ⟨e,hf⟩ := spatialFrame_exists (g := fun _ : E => g r) (x := z)
      (hg.1 _) (hg.2.1 _)
    exact hf.metricInvertible (hg.1 _)
  apply hi.injective
  rw [dual_pair hi]
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := hs w
  have he (u : E) : g r (chartD x z u) (chartD x z v) = metricInChart g x z u v := by
    rw [metricInChart_eq g x hz]
    rfl
  rw [he,dual_pair (chart_metric_inv hg hz)]
  rfl

def raisedField (g : X → Bil E) (a : X → E → E →L[ℝ] ℝ) (x : X) (z : E) :=
  (metricInChart g x z).inverse (a x z)

omit [CompactSpace X] [T2Space X] in
private lemma raised_smooth (hg : IsSmoothRiemannianMetric E g)
    {a : X → E → E →L[ℝ] ℝ} {x : X} {z : E} (hz : z ∈ (chartAt E x).target)
    (ha : ContDiffAt ℝ ∞ (a x) z) :
    ContDiffAt ℝ ∞ (raisedField g a x) z := by
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (metricInChart g x z) :=
    (chart_metric_inv hg hz).contDiffAt_map_inverse
  exact (hi.comp z (chart_metric_smooth hg hz)).clm_apply ha

omit [CompactSpace X] [T2Space X] in
private lemma raised_deriv (hg : IsSmoothRiemannianMetric E g)
    {a : X → E → E →L[ℝ] ℝ} {x : X} {z : E} (hz : z ∈ (chartAt E x).target)
    (ha : ContDiffAt ℝ ∞ (a x) z) (v : E) :
    let G := metricInChart g x
    let J := raisedField g a x
    G z (fderiv ℝ J z v + metricChristoffel G z (J z) v) v =
      fderiv ℝ (a x) z v v - a x z (metricChristoffel G z v v) := by
  intro G J
  have hG : DifferentiableAt ℝ G z := (chart_metric_smooth hg hz).differentiableAt (by simp)
  have hJ : DifferentiableAt ℝ J z := (raised_smooth hg hz ha).differentiableAt (by simp)
  have he : (fun w => G w (J w)) =ᶠ[𝓝 z] a x := by
    filter_upwards [(chartAt E x).open_target.mem_nhds hz] with w hw
    exact dual_pair (chart_metric_inv hg hw) _
  have hd := hG.hasFDerivAt.clm_apply hJ.hasFDerivAt
  have hd' : fderiv ℝ (a x) z v v =
      G z (fderiv ℝ J z v) v + fderiv ℝ G z v (J z) v := by
    rw [← he.fderiv_eq,hd.fderiv]
    rfl
  have hc : MetricCompatibleAt G (metricChristoffel G) z :=
    (sourceOfMetric hg x).hc z hz
  have ht : metricChristoffel G z (J z) v = metricChristoffel G z v (J z) :=
    (sourceOfMetric hg x).ht z hz _ _
  rw [hd',hc,ht,he.eq_of_nhds,map_add,add_apply]
  ring

omit [CompactSpace X] [T2Space X] in
theorem chartDiv_trace (hg : IsSmoothRiemannianMetric E g)
    {a : X → E → E →L[ℝ] ℝ} {x : X} {z : E} (hz : z ∈ (chartAt E x).target)
    (ha : ContDiffAt ℝ ∞ (a x) z) {ι : Type*} [Fintype ι] {e : ι → E}
    (he : SpatialFrame (metricInChart g x) z e) :
    chartDiv g x (raisedField g a x) z = volumeDensityInChart g x z *
      ∑ i, (fderiv ℝ (a x) z (e i) (e i) -
        a x z (metricChristoffel (metricInChart g x) z (e i) (e i))) := by
  let J := raisedField g a x
  let G := metricInChart g x
  have hJ : DifferentiableAt ℝ J z := (raised_smooth hg hz ha).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ G z := (chart_metric_smooth hg hz).differentiableAt (by simp)
  have hJ' : HasFDerivAt (fun p : E × ℝ => J p.1)
      ((fderiv ℝ J z).comp (ContinuousLinearMap.fst ℝ E ℝ)) (z,0) :=
    hJ.hasFDerivAt.comp (f:=Prod.fst) (z,(0:ℝ)) (hasFDerivAt_fst (𝕜:=ℝ) (p:=(z,(0:ℝ))))
  have H := densityFlux_divergence (g:=G) (Γ:=metricChristoffel G)
    hJ'.differentiableAt hG ((sourceOfMetric hg x).hs z hz)
      (chart_positive hg.2.1 x hz) ((sourceOfMetric hg x).hc z hz) he
  refine H.trans ?_
  rw [hJ'.fderiv]
  apply congrArg (volumeDensityInChart g x z * ·)
  exact Finset.sum_congr rfl fun i _ => raised_deriv hg hz ha (e i)

/-- For a covector field in compatible smooth coordinates, a nonnegative
covariant trace vanishes in every orthonormal frame. -/
theorem form_trace_zero [SecondCountableTopology X] (hg : IsSmoothRiemannianMetric E g)
    (A : X → E →L[ℝ] ℝ) (a : X → E → E →L[ℝ] ℝ)
    (ha : ∀ x, ∀ z ∈ (chartAt E x).target, ContDiffAt ℝ ∞ (a x) z)
    (he : ∀ x, ∀ z ∈ (chartAt E x).target,
      a x z = (A ((chartAt E x).symm z)).comp (chartD x z))
    (h : ∀ x, ∀ z ∈ (chartAt E x).target, ∀ e : Fin (Module.finrank ℝ E) → E,
      SpatialFrame (metricInChart g x) z e →
      0 ≤ ∑ i, (fderiv ℝ (a x) z (e i) (e i) -
        a x z (metricChristoffel (metricInChart g x) z (e i) (e i)))) :
    ∀ x, ∀ z ∈ (chartAt E x).target, ∀ e : Fin (Module.finrank ℝ E) → E,
      SpatialFrame (metricInChart g x) z e →
      0 = ∑ i, (fderiv ℝ (a x) z (e i) (e i) -
        a x z (metricChristoffel (metricInChart g x) z (e i) (e i))) := by
  let V := fun x => (g x).inverse (A x)
  let J := raisedField g a
  have hJ : ∀ x, ∀ z ∈ (chartAt E x).target, ContDiffAt ℝ ∞ (J x) z :=
    fun x z hz => raised_smooth hg hz (ha x z hz)
  have hV : ∀ x, ∀ z ∈ (chartAt E x).target, chartD x z (J x z) = V ((chartAt E x).symm z) := by
    intro x z hz
    unfold J raisedField
    rw [he x z hz]
    exact dual_change hg x hz _
  have hpos : ∀ x, ∀ z ∈ (chartAt E x).target, 0 ≤ chartDiv g x (J x) z := by
    intro x z hz
    obtain ⟨e,hfr⟩ := (sourceOfMetric hg x).basis z hz
    rw [show chartDiv g x (J x) z = _ from chartDiv_trace hg hz (ha x z hz) hfr]
    exact mul_nonneg (positive_volumeDensityInChart hg x hz).le (h x z hz e hfr)
  intro x z hz e hfr
  have H := chartDiv_zero hg V J hJ hV hpos x z hz
  rw [show chartDiv g x (J x) z = _ from chartDiv_trace hg hz (ha x z hz) hfr] at H
  exact ((mul_eq_zero.mp H).resolve_left (positive_volumeDensityInChart hg x hz).ne').symm

end Forms

/-- A smooth scalar function with nonnegative Laplacian on a compact
Riemannian manifold has zero Laplacian in every chart. -/
theorem scalar_trace_zero [SecondCountableTopology X] (hg : IsSmoothRiemannianMetric E g)
    {F : X → ℝ} (hF : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ F)
    (h : ∀ x, ∀ z ∈ (chartAt E x).target, ∀ e : Fin (Module.finrank ℝ E) → E,
      SpatialFrame (metricInChart g x) z e →
      0 ≤ ∑ i, (fderiv ℝ (fderiv ℝ (F ∘ (chartAt E x).symm)) z (e i) (e i) -
        fderiv ℝ (F ∘ (chartAt E x).symm) z
          (metricChristoffel (metricInChart g x) z (e i) (e i)))) :
    ∀ x, ∀ z ∈ (chartAt E x).target, ∀ e : Fin (Module.finrank ℝ E) → E,
      SpatialFrame (metricInChart g x) z e →
      0 = ∑ i, (fderiv ℝ (fderiv ℝ (F ∘ (chartAt E x).symm)) z (e i) (e i) -
        fderiv ℝ (F ∘ (chartAt E x).symm) z
          (metricChristoffel (metricInChart g x) z (e i) (e i))) := by
  let a := fun x : X => fderiv ℝ (F ∘ (chartAt E x).symm)
  let A := fun x => a x (chartAt E x x)
  refine form_trace_zero hg A a ?_ ?_ h
  · intro x z hz
    have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x).symm z :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds hz)
    exact (contMDiffAt_iff_contDiffAt.mp ((hF _).comp z hc)).fderiv_right (by simp)
  · intro x z hz
    ext v
    exact testPairing_inChart (fun y => chartD x z v) F hF x hz
      (F ∘ (chartAt E x).symm) (fun _ _ => rfl) rfl

end ComplexFiberBundle.Geometry.HarmonicMetrics.Siu
end
