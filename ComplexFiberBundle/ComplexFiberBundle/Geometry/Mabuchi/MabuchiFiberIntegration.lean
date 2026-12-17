import ComplexFiberBundle.Geometry.Mabuchi.OrbitStationarity

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit IntegralTransport PotentialConnection Equivariant
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
private lemma family_coeff_pos {A : Forms n Y} (ha : Kahler A)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    0 < volumeCoefficient (A c z) := by
  obtain ⟨h,hj,hp,_⟩ := (ha.1 c).2.2 z hz
  exact KahlerVolumeOrientation.positiveVolumeCoefficient _ h hj hp

private def family_ratio (B A : Forms n Y) (y : Y) : ℝ :=
  let c := Classical.choose (patchCover (n := n) y)
  volumeCoefficient (A c (reader c y)) / volumeCoefficient (B c (reader c y))

omit [CompactSpace Y] [T2Space Y] in
private lemma family_ratio_chart {A B : Forms n Y} (ha : Kahler A) (hb : Kahler B)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    family_ratio B A (c.param z) = volumeCoefficient (A c z) / volumeCoefficient (B c z) := by
  let d := Classical.choose (patchCover (n := n) (c.param z))
  have hd : c.param z ∈ chartSet d := Classical.choose_spec (patchCover (n := n) (c.param z))
  let g := changeParam c d
  let P := fderiv ℝ g z
  obtain ⟨hg,hg',he⟩ := transition_data c d hz hd
  have cov (F : Forms n Y) (hF : Kahler F) : F c z = frameForm (F d (g z)) P := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    exact hF.2 c d z g hz hg hg' he a b
  change volumeCoefficient (A d (g z)) / volumeCoefficient (B d (g z)) = _
  apply (div_eq_div_iff (family_coeff_pos hb d hg).ne' (family_coeff_pos hb c hz).ne').mpr
  rw [cov A ha,cov B hb,volumeInFrame,volumeInFrame]
  ring

omit [CompactSpace Y] [T2Space Y] in
private lemma family_inCharts {W : Set X} (ho : IsOpen W) {f : X → Y → ℝ}
    (hf : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : X × Coord n => f u.1 (c.param u.2)) (W ×ˢ c.dom))
    {x : X} (hx : x ∈ W) : Families.InCharts n f x := by
  intro y
  obtain ⟨c,sc,hy⟩ := smoothPatchCover (n := n) y
  let e := chartAt (Coord n) y
  have hey : y ∈ e.source := mem_chart_source _ _
  have hz : e y ∈ e.target := e.map_source hey
  have hy' : e.symm (e y) ∈ chartSet c := by rwa [e.left_inv hey]
  have hmd : ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ∞
      (reader c ∘ e.symm) (e y) := by
    have he : ContMDiffOn 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ∞ e.symm e.target := by
      apply contMDiffOn_chart_symm
    exact (sc.2.contMDiffAt (c.openImage.mem_nhds hy')).comp _
      (he.contMDiffAt (e.open_target.mem_nhds hz))
  have hcd : ContDiffAt ℂ ∞ (reader c ∘ e.symm) (e y) :=
    contMDiffAt_iff_contDiffAt.mp hmd
  have hcd' : ContDiffAt ℝ ∞ (reader c ∘ e.symm) (e y) := hcd.restrict_scalars ℝ
  have ht : ContDiffAt ℝ ∞ (fun u : X × Coord n => (u.1, reader c (e.symm u.2))) (x,e y) :=
    by
      have hs : ContDiffAt ℝ ∞ (@Prod.snd X (Coord n)) (x,e y) := contDiffAt_snd
      have hh := hcd'.comp (x,e y) hs
      exact contDiffAt_fst.prodMk hh
  have hsub := (hf c).contDiffAt ((ho.prod c.openDom).mem_nhds
    (show (x,reader c (e.symm (e y))) ∈ W ×ˢ c.dom from ⟨hx,(readSpec c hy').1⟩))
  apply (hsub.comp (x,e y) ht).congr_of_eventuallyEq
  have hnear : ∀ᶠ u : X × Coord n in 𝓝 (x,e y), e.symm u.2 ∈ chartSet c :=
    (show ContinuousAt (@Prod.snd X (Coord n)) (x,e y) from continuousAt_snd).tendsto
      ((e.continuousAt_symm hz).tendsto (c.openImage.mem_nhds hy'))
  filter_upwards [hnear] with u hu
  exact congrArg (f u.1) (readSpec c hu).2.1.symm

omit [CompactSpace Y] [T2Space Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
private lemma family_weight {A : Forms n Y} (h : Kahler A) (c : Patch n Y) :
    Measurable (fun x : RealCoord n => ENNReal.ofReal (volumeCoefficient (A c (realAxes n x)))) := by
  let v := fun x : RealCoord n => volumeCoefficient (A c (realAxes n x))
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

omit [CompactSpace Y] [T2Space Y] in
private lemma family_patch_integral {A : Forms n Y} (ha : Kahler A) (c : Patch n Y)
    {E : Set Y} (hm : MeasurableSet E) (he : E ⊆ chartSet c)
    {f : Y → ℝ} (hf : Continuous f) :
    (∫ y in E, f y ∂dV A) = ∫ z in paramR c ⁻¹' E ∩ realDom c,
      volumeCoefficient (A c (realAxes n z)) * f (paramR c z) := by
  rw [← Measure.restrict_restrict_of_subset he,dv_restrict ha c,chartVolume,
    setIntegral_map hm hf.aestronglyMeasurable c.meas.aemeasurable]
  let w := fun z : RealCoord n => ENNReal.ofReal (volumeCoefficient (A c (realAxes n z)))
  change (∫ z in paramR c ⁻¹' E, f (paramR c z)
    ∂((volume.restrict (realDom c)).withDensity w)) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (family_weight ha c)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) _ (param_meas c hm),
    Measure.restrict_restrict (param_meas c hm)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ((param_meas c hm).inter (domOpen c).measurableSet)] with z hz
  rw [smul_eq_mul, ENNReal.toReal_ofReal (family_coeff_pos ha c hz.2).le]

private lemma family_volume_transport {A B : Forms n Y} (ha : Kahler A) (hb : Kahler B)
    {f g : Y → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ y, g y = family_ratio B A y * f y) :
    (∫ y, f y ∂dV A) = ∫ y, g y ∂dV B := by
  classical
  have hl (c : Patch n Y) (E : Set Y) (hm : MeasurableSet E) (hs : E ⊆ chartSet c) :
      (∫ y in E, f y ∂dV A) = ∫ y in E, g y ∂dV B := by
    rw [family_patch_integral ha c hm hs hf, family_patch_integral hb c hm hs hg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem ((param_meas c hm).inter (domOpen c).measurableSet)] with z hz
    rw [he, paramR, family_ratio_chart ha hb c hz.2]
    field_simp [(family_coeff_pos hb c hz.2).ne']
  have hcov : (univ : Set Y) ⊆ ⋃ c : Patch n Y, chartSet c := by
    intro y _
    exact mem_iUnion.mpr (patchCover (n := n) y)
  obtain ⟨u,hu⟩ := isCompact_univ.elim_finite_subcover (chartSet (n := n) (Y := Y))
    (fun c => c.openImage) hcov
  have hfin (v : Finset (Patch n Y)) :
      (∫ y in ⋃ c ∈ v, chartSet c, f y ∂dV A) = ∫ y in ⋃ c ∈ v, chartSet c, g y ∂dV B := by
    induction v using Finset.induction_on with
    | empty => simp
    | @insert c v _ ih =>
      let V := ⋃ d ∈ v, chartSet d
      have hv : IsOpen V := isOpen_biUnion (fun d _ => d.openImage)
      have hm : MeasurableSet (chartSet c \ V) := c.openImage.measurableSet.diff hv.measurableSet
      have hu' : (⋃ d ∈ insert c v, chartSet d) = V ∪ (chartSet c \ V) := by
        rw [Set.union_sdiff_self]
        ext y
        simp [V,or_comm]
      have ia := (continuous_integrable ha hf)
      have ib := (continuous_integrable hb hg)
      rw [hu',setIntegral_union Set.disjoint_sdiff_right hm ia.integrableOn ia.integrableOn,
        setIntegral_union Set.disjoint_sdiff_right hm ib.integrableOn ib.integrableOn,
        hl c _ hm Set.sdiff_subset,ih]
  simpa [Set.eq_univ_of_univ_subset hu] using hfin u

private def familyIntegral {B : Forms n Y} (hb : Kahler B) : C(Y,ℝ) →L[ℝ] ℝ := by
  let L : C(Y,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ y, f y ∂dV B
      map_add' := fun f g => integral_add (continuous_integrable hb f.continuous)
        (continuous_integrable hb g.continuous)
      map_smul' := fun a f => integral_const_mul a (fun y => f y) }
  letI : IsLocallyFiniteMeasure (dV B) := dv_locallyFinite hb
  refine L.mkContinuous ((dV B).real univ) ?_
  intro f
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ f.norm_coe_le_norm)

private lemma family_slice {W : Set X} (ho : IsOpen W) {f : X → Y → ℝ}
    (hf : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : X × Coord n => f u.1 (c.param u.2)) (W ×ˢ c.dom))
    {x : X} (hx : x ∈ W) : Continuous (f x) := by
  refine (smoothFromPatches (n := n) (p := f x) ?_).1
  intro c z hz
  have h := (hf c).contDiffAt ((ho.prod c.openDom).mem_nhds
    (show (x,z) ∈ W ×ˢ c.dom from ⟨hx,hz⟩))
  exact h.comp z (contDiffAt_const.prodMk contDiffAt_id)

private lemma family_fixed_smooth {B : Forms n Y} (hb : Kahler B) {W : Set X} (ho : IsOpen W)
    {f : X → Y → ℝ}
    (hf : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : X × Coord n => f u.1 (c.param u.2)) (W ×ˢ c.dom)) :
    ContDiffOn ℝ ∞ (fun x => ∫ y, f x y ∂dV B) W := by
  let g : X → C(Y,ℝ) := fun x => Families.pack (f x)
  have ge (x) (hx : x ∈ W) (y) : g x y = f x y :=
    Families.pack_apply (family_slice ho hf hx) y
  have gs : ContDiffOn ℝ ∞ g W := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    apply Families.smooth (m := n)
    filter_upwards [ho.mem_nhds hx] with t ht
    intro y
    apply (family_inCharts ho hf ht y).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.tendsto (ho.mem_nhds ht)] with u hu
    exact ge _ hu _
  apply ((familyIntegral hb).contDiff.comp_contDiffOn gs).congr
  intro x hx
  exact integral_congr_ae (ae_of_all _ (fun y => (ge x hx y).symm))
theorem family_pair_smooth {W : Set X} (ho : IsOpen W)
    {F : X → Forms n Y} {p q : X → Y → ℝ}
    (hk : ∀ x ∈ W, Kahler (F x))
    (hf : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : X × Coord n => F u.1 c u.2) (W ×ˢ c.dom))
    (hp : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : X × Coord n => p u.1 (c.param u.2)) (W ×ˢ c.dom))
    (hq : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun u : X × Coord n => q u.1 (c.param u.2)) (W ×ˢ c.dom)) :
    ContDiffOn ℝ ∞ (fun x => potentialMetric (F x) (p x) (q x)) W := by
  intro x hx
  let g : X → Y → ℝ := fun t y => family_ratio (F x) (F t) y * (p t y * q t y)
  have hg (c : Patch n Y) : ContDiffOn ℝ ∞
      (fun u : X × Coord n => g u.1 (c.param u.2)) (W ×ˢ c.dom) := by
    apply ContDiffOn.congr (f := fun u : X × Coord n =>
      volumeCoefficient (F u.1 c u.2) / volumeCoefficient (F x c u.2) *
        (p u.1 (c.param u.2) * q u.1 (c.param u.2)))
    · intro u hu
      have hn := (hf c).contDiffAt ((ho.prod c.openDom).mem_nhds hu)
      have hd := ((hk x hx).1 c).1.contDiffAt (c.openDom.mem_nhds hu.2)
      apply ContDiffWithinAt.mul _ ((hp c u hu).mul (hq c u hu))
      exact (((coeffSmooth _).comp u hn).div
        ((coeffSmooth _).comp u (hd.comp u contDiffAt_snd))
        (family_coeff_pos (hk x hx) c hu.2).ne').contDiffWithinAt
    · intro u hu
      exact congrArg (fun a => a * (p u.1 (c.param u.2) * q u.1 (c.param u.2)))
        (family_ratio_chart (hk u.1 hu.1) (hk x hx) c hu.2)
  refine ((family_fixed_smooth (hk x hx) ho hg).congr ?_) x hx
  intro t ht
  exact family_volume_transport (hk t ht) (hk x hx)
    ((family_slice ho hp ht).mul (family_slice ho hq ht))
    (family_slice ho hg ht) (fun _ => rfl)

end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end
