import NonlinearBKNMorphism.Geometry.Mabuchi.KahlerPositiveDensity
import NonlinearBKNMorphism.Geometry.Mabuchi.CompactCoordinateIntegration
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ContDiff Manifold Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative

namespace ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport

set_option maxHeartbeats 2400000

/- Identification of the measure-lattice definition of dV with its
   coordinate densities. In particular integrals supported in one patch
   can be computed using a fixed real Lebesgue measure. -/

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

def chartSet (c : Patch n Y) : Set Y := c.param '' c.dom

def realDom (c : Patch n Y) : Set (RealCoord n) := realAxes n ⁻¹' c.dom

def paramR (c : Patch n Y) (x : RealCoord n) : Y := c.param (realAxes n x)

def reader (c : Patch n Y) : Y → Coord n := Classical.choose (patchInverse c)

def invR (c : Patch n Y) (y : Y) : RealCoord n := (realAxes n).symm (reader c y)

def changeParam (c d : Patch n Y) : Coord n → Coord n := reader d ∘ c.param

lemma readSpec (c : Patch n Y) {y : Y} (hy : y ∈ chartSet c) :
    reader c y ∈ c.dom ∧ c.param (reader c y) = y ∧
    MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) (reader c) y :=
  (Classical.choose_spec (patchInverse c)).2 y hy

lemma domOpen (c : Patch n Y) : IsOpen (realDom c) :=
  c.openDom.preimage (realAxes n).continuous

lemma param_mem (c : Patch n Y) {x : RealCoord n} (hx : x ∈ realDom c) :
    paramR c x ∈ chartSet c := ⟨_,hx,rfl⟩

lemma param_meas (c : Patch n Y) : Measurable (paramR c) := c.meas

lemma param_cont (c : Patch n Y) {x : RealCoord n} (hx : x ∈ realDom c) :
    ContinuousAt (paramR c) x :=
  (c.hol _ hx).continuousAt.comp (realAxes n).continuous.continuousAt

lemma inv_mem (c : Patch n Y) {y : Y} (hy : y ∈ chartSet c) : invR c y ∈ realDom c := by
  change realAxes n ((realAxes n).symm (reader c y)) ∈ c.dom
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (readSpec c hy).1

lemma inv_cont (c : Patch n Y) {y : Y} (hy : y ∈ chartSet c) : ContinuousAt (invR c) y :=
  (realAxes n).symm.continuous.continuousAt.comp (readSpec c hy).2.2.continuousAt

lemma param_inv (c : Patch n Y) {y : Y} (hy : y ∈ chartSet c) : paramR c (invR c y) = y := by
  unfold paramR invR
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (readSpec c hy).2.1

lemma inv_param (c : Patch n Y) {x : RealCoord n} (hx : x ∈ realDom c) : invR c (paramR c x) = x := by
  have he : reader c (c.param (realAxes n x)) = realAxes n x :=
    (Classical.choose_spec (patchInverse c)).1 _ hx
  unfold invR paramR
  rw [he,ContinuousLinearEquiv.symm_apply_apply]

lemma param_inj (c : Patch n Y) : Set.InjOn (paramR c) (realDom c) := by
  intro x hx y hy he
  exact (inv_param c hx).symm.trans ((congrArg (invR c) he).trans (inv_param c hy))

lemma compact_image (c : Patch n Y) {K : Set (RealCoord n)} (hk : IsCompact K)
    (hsub : K ⊆ realDom c) : IsCompact (paramR c '' K) :=
  hk.image_of_continuousOn (fun _ hx => (param_cont c (hsub hx)).continuousWithinAt)

lemma smallBall (c : Patch n Y) {x : RealCoord n} (hx : x ∈ realDom c) :
    ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ realDom c := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp ((domOpen c).mem_nhds hx)
  refine ⟨r/2,half_pos hr,?_⟩
  intro y hy
  exact h (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt (half_lt_self hr)))

lemma good_in_chart {om : Forms n Y} (h : Kahler om) (c : Patch n Y) {z : Coord n}
    (hz : z ∈ c.dom) : GoodPair (om c z) :=
  ⟨((h.1 c).2.2 z hz).1,((h.1 c).2.2 z hz).2.2.1⟩

def rho (om : Forms n Y) (c : Patch n Y) (x : RealCoord n) : ℝ :=
  density (om c (realAxes n x))

lemma rhoSmooth {om : Forms n Y} (h : Kahler om) (c : Patch n Y)
    {x : RealCoord n} (hx : x ∈ realDom c) : ContDiffAt ℝ ∞ (rho om c) x := by
  have ha := (h.1 c).1.contDiffAt (c.openDom.mem_nhds hx)
  exact (densitySmooth _).comp x (ha.comp x (clmAt (realAxes n).toContinuousLinearMap x))

def realRep (P : Coord n →L[ℝ] Coord n) : RealCoord n →L[ℝ] RealCoord n :=
  (realAxes n).symm.toContinuousLinearMap.comp (P.comp (realAxes n).toContinuousLinearMap)

lemma realRepDeriv {g : Coord n → Coord n} {x : RealCoord n}
    (h : DifferentiableAt ℝ g (realAxes n x)) :
    HasFDerivAt (fun y => (realAxes n).symm (g (realAxes n y)))
      (realRep (fderiv ℝ g (realAxes n x))) x :=
  (realAxes n).symm.toContinuousLinearMap.hasFDerivAt.comp x
    (h.hasFDerivAt.comp x (realAxes n).toContinuousLinearMap.hasFDerivAt)

lemma realRep_det (P : Coord n →L[ℝ] Coord n) : (realRep P).det = (frameMatrix P).det := by
  have he : LinearMap.toMatrix' (realRep P).toLinearMap = frameMatrix P := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change (realAxes n).symm (P (realAxes n (basisRay j))) i = _
    rw [realAxes_ray]
    rfl
  change LinearMap.det (realRep P).toLinearMap = _
  rw [← LinearMap.det_toMatrix', he]

private lemma chartEval {om : Forms n Y} (h : Kahler om) (c : Patch n Y)
    (s : Set Y) (hs : MeasurableSet s) :
    chartVolume om c s = ∫⁻ x in paramR c ⁻¹' s ∩ realDom c, ENNReal.ofReal (rho om c x) := by
  rw [chartVolume, Measure.map_apply c.meas hs, coordinateVolume,
    withDensity_apply _ (c.meas hs)]
  change (∫⁻ x in paramR c ⁻¹' s,
    ENNReal.ofReal (volumeCoefficient (om c (realAxes n x))) ∂(volume.restrict (realDom c))) = _
  rw [Measure.restrict_restrict (param_meas c hs)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem ((param_meas c hs).inter (domOpen c).measurableSet)] with x hx
  exact (densityENN (good_in_chart h c hx.2)).symm

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

lemma transition_data (c d : Patch n Y) {z : Coord n} (hz : z ∈ c.dom)
    (hy : c.param z ∈ chartSet d) :
    changeParam c d z ∈ d.dom ∧ DifferentiableAt ℂ (changeParam c d) z ∧
    ∀ᶠ w in 𝓝 z, c.param w = d.param (changeParam c d w) := by
  have hd := readSpec d hy
  have hh : MDifferentiableAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) (changeParam c d) z :=
    hd.2.2.comp z (c.hol z hz)
  refine ⟨hd.1,mdifferentiableAt_iff_differentiableAt.mp hh,?_⟩
  have hm : ∀ᶠ w in 𝓝 z, c.param w ∈ chartSet d :=
    (c.hol z hz).continuousAt.tendsto (d.openImage.mem_nhds hy)
  exact hm.mono fun w hw => (readSpec d hw).2.1.symm

variable [BorelSpace Y]

 /-- Smoothness in both directions of a parametrization used for cutoffs. -/
def SmoothPatch (c : Patch n Y) : Prop :=
  ContMDiffOn 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ∞ c.param c.dom ∧
  ContMDiffOn 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ∞ (reader c) (chartSet c)

/-- The manifold atlas supplies a covering by smooth patches. The extension
    by the chart center ensures measurability on the entire coordinate space. -/
lemma smoothPatchCover (y : Y) : ∃ c : Patch n Y, SmoothPatch c ∧ y ∈ chartSet c := by
  classical
  let e := chartAt (Coord n) y
  let F : Coord n → Y := fun z => if z ∈ e.target then e.symm z else y
  have hon (z : Coord n) (hz : z ∈ e.target) : F z = e.symm z := if_pos hz
  have him : F '' e.target = e.source := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [hon z hz]
      exact e.map_target hz
    · intro hx
      exact ⟨e x,e.map_source hx,(hon _ (e.map_source hx)).trans (e.left_inv hx)⟩
  have hforward : ContMDiffOn 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ∞ e e.source := by
    apply contMDiffOn_chart
  have hback : ContMDiffOn 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ∞ e.symm e.target := by
    apply contMDiffOn_chart_symm
  have hF : ContMDiffOn 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ∞ F e.target := by
    apply hback.congr
    intro z hz
    simp [F,hz]
  have hm : Measurable F := by
    apply measurable_of_isOpen
    intro V hV
    have ho : IsOpen (e.target ∩ F ⁻¹' V) := by
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      have hc : ContinuousAt F z :=
        hF.continuousOn.continuousAt (e.open_target.mem_nhds hz.1)
      exact inter_mem (e.open_target.mem_nhds hz.1) (hc.tendsto (hV.mem_nhds hz.2))
    have he : F ⁻¹' V = (e.target ∩ F ⁻¹' V) ∪
        (e.targetᶜ ∩ (fun _ : Coord n => y) ⁻¹' V) := by
      ext z
      by_cases hz : z ∈ e.target <;> simp [F,hz]
    rw [he]
    have hconst : Measurable (fun _ : Coord n => y) := measurable_const
    exact ho.measurableSet.union
      (e.open_target.measurableSet.compl.inter (hconst hV.measurableSet))
  let c : Patch n Y :=
    { dom := e.target
      param := F
      openDom := e.open_target
      openImage := by
        rw [him]
        exact e.open_source
      meas := hm.comp (realAxes n).continuous.measurable
      hol := by
        intro z hz
        exact (hF.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
      inverse := by
        refine ⟨e,?_⟩
        intro z hz
        rw [hon z hz]
        exact ⟨e.right_inv hz,(hforward.contMDiffAt
          (e.open_source.mem_nhds (e.map_target hz))).mdifferentiableAt (by simp)⟩ }
  have hset : chartSet c = e.source := him
  have he : ContMDiffOn 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ∞ e (chartSet c) := by
    rw [hset]
    exact hforward
  refine ⟨c,⟨hF,?_⟩,?_⟩
  · apply he.congr
    intro a ha
    have hr := readSpec c ha
    have ht : reader c a ∈ e.target := hr.1
    have hv : e.symm (reader c a) = a := (hon _ ht).symm.trans hr.2.1
    have heq : reader c a = e a := (e.right_inv ht).symm.trans (congrArg e hv)
    simp only [heq]
  · rw [hset]
    exact mem_chart_source (Coord n) y

lemma in_chart_continuous {f : Y → ℝ}
    (h : ∀ (c : Patch n Y), SmoothPatch c → ∀ x ∈ realDom c,
      ContinuousAt (f ∘ paramR c) x) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨c,hreg,hy⟩ := smoothPatchCover (n := n) y
  have hc : ContinuousAt ((f ∘ paramR c) ∘ invR c) y :=
    (h c hreg _ (inv_mem c hy)).comp (inv_cont c hy)
  have ht : Tendsto ((f ∘ paramR c) ∘ invR c) (𝓝 y) (𝓝 (f y)) := by
    simpa only [ContinuousAt,Function.comp_apply,param_inv c hy] using hc
  apply ht.congr'
  filter_upwards [c.openImage.mem_nhds hy] with z hz
  exact congrArg f (param_inv c hz)

private lemma chartOverlap {om : Forms n Y} (h : Kahler om) (c d : Patch n Y)
    (s : Set Y) (hs : MeasurableSet s) :
    chartVolume om c (s ∩ chartSet d) = chartVolume om d (s ∩ chartSet c) := by
  let D := paramR c ⁻¹' (s ∩ chartSet d) ∩ realDom c
  let E := paramR d ⁻¹' (s ∩ chartSet c) ∩ realDom d
  let g := changeParam c d
  let F := fun x => invR d (paramR c x)
  let P := fun x => realRep (fderiv ℝ g (realAxes n x))
  have hc : MeasurableSet (chartSet c) := c.openImage.measurableSet
  have hd : MeasurableSet (chartSet d) := d.openImage.measurableSet
  have hD : MeasurableSet D := (param_meas c (hs.inter hd)).inter (domOpen c).measurableSet
  have hF (x) (hx : x ∈ D) : F x ∈ realDom d ∧ paramR d (F x) = paramR c x :=
    ⟨inv_mem d hx.1.2,param_inv d hx.1.2⟩
  have hinj : Set.InjOn F D := by
    intro x hx y hy he
    apply param_inj c hx.2 hy.2
    exact (hF x hx).2.symm.trans ((congrArg (paramR d) he).trans (hF y hy).2)
  have him : F '' D = E := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨?_,(hF x hx).1⟩
      change paramR d (F x) ∈ s ∩ chartSet c
      rw [(hF x hx).2]
      exact ⟨hx.1.1,param_mem c hx.2⟩
    · intro hy
      refine ⟨invR c (paramR d y),?_,?_⟩
      · refine ⟨?_,inv_mem c hy.1.2⟩
        change paramR c (invR c (paramR d y)) ∈ s ∩ chartSet d
        rw [param_inv c hy.1.2]
        exact ⟨hy.1.1,param_mem d hy.2⟩
      · change invR d (paramR c (invR c (paramR d y))) = y
        rw [param_inv c hy.1.2,inv_param d hy.2]
  have hdiff (x) (hx : x ∈ D) : HasFDerivWithinAt F (P x) D x := by
    have hh := (transition_data c d hx.2 hx.1.2).2.1
    exact (realRepDeriv (x := x) (g := g) (hh.restrictScalars ℝ)).hasFDerivWithinAt
  have hchange : (∫⁻ y in F '' D, ENNReal.ofReal (rho om d y)) =
      ∫⁻ x in D, ENNReal.ofReal |(P x).det| * ENNReal.ofReal (rho om d (F x)) := by
    exact lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := volume) hD hdiff hinj (fun y => ENNReal.ofReal (rho om d y))
  rw [chartEval h c _ (hs.inter hd), chartEval h d _ (hs.inter hc)]
  change (∫⁻ x in D, ENNReal.ofReal (rho om c x)) = ∫⁻ x in E, ENNReal.ofReal (rho om d x)
  rw [← him,hchange]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hD] with x hx
  let z := realAxes n x
  let L := fderiv ℝ g z
  obtain ⟨hz',hg,he⟩ := transition_data c d hx.2 hx.1.2
  have ht : om c z = frameForm (om d (g z)) L := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    exact h.2 c d z g hx.2 hz' hg he a b
  have hv : density (om c z) = (frameMatrix L).det * density (om d (g z)) := by
    rw [ht,density_frame]
  have hpos := density_nonneg (good_in_chart h c hx.2)
  have hpos' := density_nonneg (good_in_chart h d hz')
  have habs : density (om c z) = |(realRep L).det| * density (om d (g z)) := by
    rw [realRep_det]
    calc
      _ = |density (om c z)| := (abs_of_nonneg hpos).symm
      _ = _ := by rw [hv,abs_mul,abs_of_nonneg hpos']
  have hy : realAxes n (F x) = g z := (realAxes n).apply_symm_apply _
  change ENNReal.ofReal (density (om c z)) = ENNReal.ofReal |(realRep L).det| *
    ENNReal.ofReal (density (om d (realAxes n (F x))))
  rw [hy,habs,ENNReal.ofReal_mul (abs_nonneg _)]

private lemma chart_supported {om : Forms n Y} (h : Kahler om) (c : Patch n Y)
    (s : Set Y) (hs : MeasurableSet s) :
    chartVolume om c s = chartVolume om c (s ∩ chartSet c) := by
  have hc : MeasurableSet (chartSet c) := c.openImage.measurableSet
  rw [chartEval h c s hs,chartEval h c _ (hs.inter hc)]
  have he : paramR c ⁻¹' s ∩ realDom c = paramR c ⁻¹' (s ∩ chartSet c) ∩ realDom c := by
    ext x
    exact ⟨fun hx => ⟨⟨hx.1,param_mem c hx.2⟩,hx.2⟩,fun hx => ⟨hx.1.1,hx.2⟩⟩
  rw [he]

/-- Restricting the least upper bound to a patch recovers its coordinate measure. -/
theorem dv_restrict {om : Forms n Y} (h : Kahler om) (c : Patch n Y) :
    (dV om).restrict (chartSet c) = chartVolume om c := by
  have hc : MeasurableSet (chartSet c) := c.openImage.measurableSet
  have hle (d : Patch n Y) : chartVolume om d ≤ dV om := by
    unfold dV
    exact le_sSup ⟨d,rfl⟩
  have hbig : dV om ≤ chartVolume om c + (dV om).restrict (chartSet c)ᶜ := by
    unfold dV
    apply sSup_le
    rintro _ ⟨d,rfl⟩
    apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.add_apply,Measure.restrict_apply hs]
    have hsub : s ⊆ (s ∩ chartSet c) ∪ (s ∩ (chartSet c)ᶜ) := by
      intro x hx
      by_cases hx' : x ∈ chartSet c
      · exact Or.inl ⟨hx,hx'⟩
      · exact Or.inr ⟨hx,hx'⟩
    calc
      chartVolume om d s ≤ chartVolume om d (s ∩ chartSet c) +
          chartVolume om d (s ∩ (chartSet c)ᶜ) :=
        (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ _ := by
        rw [chartOverlap h d c s hs]
        exact add_le_add (measure_mono Set.inter_subset_left) (hle d _)
  apply Measure.ext
  intro s hs
  rw [Measure.restrict_apply hs]
  apply le_antisymm
  · have hb := hbig (s ∩ chartSet c)
    have he : (s ∩ chartSet c) ∩ (chartSet c)ᶜ = ∅ := by
      ext x
      simp only [Set.mem_inter_iff,Set.mem_compl_iff,Set.notMem_empty,iff_false]
      exact fun hx => hx.2 hx.1.2
    rw [Measure.add_apply,Measure.restrict_apply (hs.inter hc),he,measure_empty,add_zero] at hb
    exact hb.trans (measure_mono Set.inter_subset_left)
  · rw [chart_supported h c s hs]
    exact hle c _

variable [T2Space Y]

theorem dv_locallyFinite {om : Forms n Y} (h : Kahler om) : IsLocallyFiniteMeasure (dV om) := by
  refine ⟨fun y => ?_⟩
  obtain ⟨c,hy⟩ := patchCover (n := n) y
  obtain ⟨r,hr,hsub⟩ := smallBall c (inv_mem c hy)
  let K := closedBall (invR c y) r
  let S := paramR c '' K
  have hk : IsCompact K := isCompact_closedBall _ _
  have hs : IsCompact S := compact_image c hk hsub
  have hsc : S ⊆ chartSet c := by
    rintro _ ⟨x,hx,rfl⟩
    exact param_mem c (hsub hx)
  have hn : S ∈ 𝓝 y := by
    have hb : K ∈ 𝓝 (invR c y) := closedBall_mem_nhds _ hr
    filter_upwards [c.openImage.mem_nhds hy,(inv_cont c hy).tendsto hb] with z hz hzr
    exact ⟨_,hzr,param_inv c hz⟩
  refine ⟨S,hn,?_⟩
  have he := congrArg (fun μ : Measure Y => μ S) (dv_restrict h c)
  change (dV om).restrict (chartSet c) S = chartVolume om c S at he
  rw [Measure.restrict_apply hs.measurableSet,Set.inter_eq_self_of_subset_left hsc] at he
  rw [he,chartEval h c S hs.measurableSet]
  have hk' : paramR c ⁻¹' S ∩ realDom c = K := by
    ext x
    constructor
    · rintro ⟨⟨z,hz,heq⟩,hx⟩
      exact param_inj c (hsub hz) hx heq ▸ hz
    · intro hx
      exact ⟨⟨x,hx,rfl⟩,hsub hx⟩
  rw [hk']
  have hc : ContinuousOn (rho om c) K :=
    fun _ hx => (rhoSmooth h c (hsub hx)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (hk.image_of_continuousOn hc).bddAbove
  apply lt_of_le_of_lt (b := ∫⁻ _x in K, ENNReal.ofReal C)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal (hC ⟨x,hx,rfl⟩)
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hk.measure_lt_top

lemma continuous_integrable [CompactSpace Y] {om : Forms n Y} (h : Kahler om)
    {F : Y → ℝ} (hf : Continuous F) : Integrable F (dV om) := by
  letI := dv_locallyFinite h
  have hi : IntegrableOn F Set.univ (dV om) := hf.continuousOn.integrableOn_compact isCompact_univ
  simpa only [integrableOn_univ] using hi

private lemma weight_meas {om : Forms n Y} (h : Kahler om) (c : Patch n Y) :
    Measurable (fun x : RealCoord n => ENNReal.ofReal (volumeCoefficient (om c (realAxes n x)))) := by
  let v := fun x : RealCoord n => volumeCoefficient (om c (realAxes n x))
  have hv : Measurable v := by
    apply measurable_of_isOpen
    intro S hS
    have ho : IsOpen (realDom c ∩ v ⁻¹' S) := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      have ha := (h.1 c).1.contDiffAt (c.openDom.mem_nhds hx.1)
      have hc : ContinuousAt v x := ((coeffSmooth _).comp x
        (ha.comp x (clmAt (realAxes n).toContinuousLinearMap x))).continuousAt
      exact inter_mem ((domOpen c).mem_nhds hx.1) (hc.tendsto (hS.mem_nhds hx.2))
    let b := volumeCoefficient (0 : Bilinear n)
    have he : v ⁻¹' S = (realDom c ∩ v ⁻¹' S) ∪
        ((realDom c)ᶜ ∩ (fun _ : RealCoord n => b) ⁻¹' S) := by
      ext x
      by_cases hx : x ∈ realDom c
      · simp [hx]
      · have hz : v x = b := by
          unfold v b
          rw [(h.1 c).2.1 _ hx]
        simp [hx,hz]
    rw [he]
    exact ho.measurableSet.union ((domOpen c).measurableSet.compl.inter
      (measurable_const hS.measurableSet))
  exact hv.ennreal_ofReal

/-- Integration in one chart for functions supported in a compact
    subset of its image. -/
theorem integral_in_patch {om : Forms n Y} (h : Kahler om) (c : Patch n Y)
    {K : Set (RealCoord n)} (hk : IsCompact K) (hsub : K ⊆ realDom c)
    {F : Y → ℝ} (hf : Continuous F) (hz : ∀ y ∉ paramR c '' K, F y = 0) :
    (∫ y, F y ∂dV om) = ∫ x in K, F (paramR c x) * rho om c x := by
  have hc : MeasurableSet (chartSet c) := c.openImage.measurableSet
  have hoff (y) (hy : y ∉ chartSet c) : F y = 0 := by
    apply hz
    rintro ⟨x,hx,rfl⟩
    exact hy (param_mem c (hsub hx))
  rw [← supportIntegral (dV om) F hc hoff,dv_restrict h c,chartVolume,
    integral_map c.meas.aemeasurable hf.aestronglyMeasurable]
  let w := fun x : RealCoord n => ENNReal.ofReal (volumeCoefficient (om c (realAxes n x)))
  change (∫ x, F (paramR c x) ∂((volume.restrict (realDom c)).withDensity w)) = _
  calc
    _ = ∫ x in realDom c, (w x).toReal • F (paramR c x) := by
      apply integral_withDensity_eq_integral_toReal_smul
      · exact weight_meas h c
      · exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
    _ = ∫ x in realDom c, F (paramR c x) * rho om c x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (domOpen c).measurableSet] with x hx
      have hg := good_in_chart h c hx
      change (ENNReal.ofReal (volumeCoefficient (om c (realAxes n x)))).toReal * F (paramR c x) = _
      rw [← densityENN hg,ENNReal.toReal_ofReal (density_nonneg hg),mul_comm]
      rfl
    _ = _ := by
      apply integralSubset volume _ (domOpen c).measurableSet hk.measurableSet hsub
      intro x hx hn
      have hnot : paramR c x ∉ paramR c '' K := by
        rintro ⟨z,hz,he⟩
        exact hn (param_inj c (hsub hz) hx he ▸ hz)
      rw [hz _ hnot,zero_mul]

end ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
end
