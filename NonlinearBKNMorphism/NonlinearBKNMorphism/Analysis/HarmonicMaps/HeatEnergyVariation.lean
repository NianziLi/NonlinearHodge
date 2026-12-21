import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatEnergyBalance

noncomputable section
open Filter Set
open scoped ContDiff Manifold Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open Hadamard CompactRealFormMetricDescent

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X E Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]
    {g : X → Bil E} {h : Y → Bil F} {u : X × ℝ → Y} {a b : X × ℝ → ℝ}

private theorem flowChartSmooth (H : MetricHeatFlow g h u a b)
    (x : X) (y : Y) {p : E × ℝ}
    (hp : p ∈ (chartAt E x).target ×ˢ Ioo (-1:ℝ) 1)
    (hy : u ((chartAt E x).symm p.1,p.2) ∈ (chartAt F y).source) :
    let P := fun w : E × ℝ => ((chartAt E x).symm w.1,w.2)
    ContDiffAt ℝ ∞ (chartAt F y ∘ u ∘ P) p ∧
      ∀ᶠ z in 𝓝 p, u (P z) ∈ (chartAt F y).source := by
  let P := fun w : E × ℝ => ((chartAt E x).symm w.1,w.2)
  have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x).symm p.1 :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds hp.1)
  have h₁ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,E) ∞ Prod.fst p :=
    contMDiffAt_iff_contDiffAt.mpr contDiff_fst.contDiffAt
  have h₂ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,ℝ) ∞ Prod.snd p :=
    contMDiffAt_iff_contDiffAt.mpr contDiff_snd.contDiffAt
  have h₃ : ContMDiffAt ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,F) ∞ u (P p) :=
    H.smooth.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _,hp.2⟩)
  have h₄ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,F) ∞ (u ∘ P) p :=
    h₃.comp p ((he.comp p h₁).prodMk h₂)
  have h₅ : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F y) (u (P p)) :=
    contMDiffOn_chart.contMDiffAt ((chartAt F y).open_source.mem_nhds hy)
  exact ⟨contMDiffAt_iff_contDiffAt.mp (h₅.comp p h₄),
    h₄.continuousAt ((chartAt F y).open_source.mem_nhds hy)⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The local energy law in fixed source and target charts. The
coordinate divergence uses the Gram density and the real basis
that defines the chart volume, even when the source has rank zero. -/
theorem MetricHeatFlow.energyVariation
    (H : MetricHeatFlow g h u a b)
    (hG : IsSmoothRiemannianMetric E g) (hH : IsSmoothRiemannianMetric F h)
    (x : X) (y : Y) {p : E × ℝ}
    (hp : p ∈ (chartAt E x).target ×ˢ Ioo (-1:ℝ) 1)
    (hy : u ((chartAt E x).symm p.1,p.2) ∈ (chartAt F y).source) :
    let P := fun w : E × ℝ => ((chartAt E x).symm w.1,w.2)
    let v := chartAt F y ∘ u ∘ P
    let G := metricInChart g x
    let D := metricInChart h y
    chartVolumeDensity (G p.1) * (fderiv ℝ (a ∘ P) p (0,1) + 2 * b (P p)) =
      2 * ∑ i, fderiv ℝ (densityFlux G (heatCurrent G D v) i) p (Module.finBasis ℝ E i,0) := by
  let P := fun w : E × ℝ => ((chartAt E x).symm w.1,w.2)
  let v := chartAt F y ∘ u ∘ P
  let S := sourceOfMetric hG x
  let T := sourceOfMetric hH y
  have hp' : p.1 ∈ S.U := hp.1
  have hq : v p ∈ T.U := (chartAt F y).map_source hy
  obtain ⟨hr,hU⟩ := flowChartSmooth H x y hp hy
  obtain ⟨e,he,hheat,_,hb⟩ := H.equation x y p hp hy
  have ha : a ∘ P =ᶠ[𝓝 p] spatialEnergy S.g T.g v p.1 e := by
    filter_upwards [((chartAt E x).open_target.prod isOpen_Ioo).mem_nhds hp, hU] with z hz hz'
    obtain ⟨c,hc,_,ha,_⟩ := H.equation x y z hz hz'
    have hi := hc.metricInvertible (S.hs _ hz.1)
    exact ha.trans (spatialTrace_eq_frame S.g p.1 e (spatialPair T.g v (spatialDifferential v))
      z c (S.hs _ hp') he hc hi).symm
  change chartVolumeDensity (S.g p.1) * (fderiv ℝ (a ∘ P) p (0,1) + 2 * b (P p)) =
    2 * ∑ i, fderiv ℝ (densityFlux S.g (heatCurrent S.g T.g v) i) p (Module.finBasis ℝ E i,0)
  change b (P p) = velocitySquare T.g v p at hb
  rw [ha.fderiv_eq, hb]
  exact heatEnergy_balance hp' hq (hr.of_le (by simp)) e he
    (chart_positive hG.2.1 x hp.1) hheat


private lemma chartMetricSmooth {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {M : Type*} [TopologicalSpace M] [ChartedSpace L M]
    [IsManifold 𝓘(ℝ,L) ∞ M] {k : M → Bil L} (hk : IsSmoothRiemannianMetric L k)
    (x : M) {z : L} (hz : z ∈ (chartAt L x).target) :
    ContDiffAt ℝ ∞ (metricInChart k x) z := by
  have h := metricInChart_smooth hk x _ ((chartAt L x).map_target hz)
  rw [(chartAt L x).right_inv hz] at h
  exact h

/-- Interior smoothness of the two scalar densities, the energy current
and every density-weighted coordinate component of the current. -/
theorem MetricHeatFlow.energyRegular
    (H : MetricHeatFlow g h u a b)
    (hG : IsSmoothRiemannianMetric E g) (hH : IsSmoothRiemannianMetric F h)
    (x : X) (y : Y) {p : E × ℝ}
    (hp : p ∈ (chartAt E x).target ×ˢ Ioo (-1:ℝ) 1)
    (hy : u ((chartAt E x).symm p.1,p.2) ∈ (chartAt F y).source) :
    let P := fun w : E × ℝ => ((chartAt E x).symm w.1,w.2)
    let v := chartAt F y ∘ u ∘ P
    let G := metricInChart g x
    let D := metricInChart h y
    let J := heatCurrent G D v
    ContDiffAt ℝ ∞ (a ∘ P) p ∧ ContDiffAt ℝ ∞ (b ∘ P) p ∧ ContDiffAt ℝ ∞ J p ∧
      ∀ i, ContDiffAt ℝ ∞ (densityFlux G J i) p := by
  intro P v G D J
  let S := sourceOfMetric hG x
  obtain ⟨hr,hU⟩ := flowChartSmooth H x y hp hy
  obtain ⟨e,he,_⟩ := H.equation x y p hp hy
  have hEq : ∀ᶠ z in 𝓝 p, a (P z) = spatialEnergy G D v p.1 e z ∧
      b (P z) = velocitySquare D v z := by
    filter_upwards [((chartAt E x).open_target.prod isOpen_Ioo).mem_nhds hp, hU] with z hz hz'
    obtain ⟨c,hc,_,ha,hb⟩ := H.equation x y z hz hz'
    have hi := hc.metricInvertible (S.hs _ hz.1)
    exact ⟨ha.trans (spatialTrace_eq_frame G p.1 e (spatialPair D v (spatialDifferential v))
      z c (S.hs _ hp.1) he hc hi).symm,hb⟩
  have hs := S.hs _ hp.1
  have hi := he.metricInvertible hs
  have hg : ContDiffAt ℝ ∞ (fun z : E × ℝ => G z.1) p :=
    (chartMetricSmooth hG x hp.1).comp p contDiffAt_fst
  have hgi : ContDiffAt ℝ ∞ (fun z : E × ℝ => (G z.1).inverse) p := by
    have h₁ : ContDiffAt ℝ ∞ (fun B : Bil E => B.inverse) (G p.1) :=
      hi.contDiffAt_map_inverse
    exact h₁.comp p hg
  have hh : ContDiffAt ℝ ∞ (fun z => D (v z)) p :=
    ContDiffAt.comp p (g := D) (f := v) (chartMetricSmooth hH y ((chartAt F y).map_source hy)) hr
  have hv : ContDiffAt ℝ ∞ (fderiv ℝ v) p := hr.fderiv_right (by simp)
  have hd (V : E × ℝ) : ContDiffAt ℝ ∞ (fun z => fderiv ℝ v z V) p :=
    hv.clm_apply (𝕜 := ℝ) contDiffAt_const
  have hw (V W : E × ℝ) : ContDiffAt ℝ ∞
      (fun z => D (v z) (fderiv ℝ v z V) (fderiv ℝ v z W)) p :=
    (hh.clm_apply (𝕜 := ℝ) (hd V)).clm_apply (𝕜 := ℝ) (hd W)
  have hJ : ContDiffAt ℝ ∞ J p :=
    hgi.clm_apply (𝕜 := ℝ) ((hh.clm_apply (𝕜 := ℝ) (hd (0,1))).clm_comp
      (hv.clm_comp (contDiffAt_const (c := ContinuousLinearMap.inl ℝ E ℝ))))
  refine ⟨?_,(hw (0,1) (0,1)).congr_of_eventuallyEq (hEq.mono fun _ h => h.2),hJ,?_⟩
  · have hc (i j) : ContDiffAt ℝ ∞ (fun z : E × ℝ =>
        inverseMetricCoeff G p.1 (e i) (e j) z.1) p :=
      ((G p.1).contDiff.contDiffAt.comp p
        (hgi.clm_apply (𝕜 := ℝ) contDiffAt_const)).clm_apply (𝕜 := ℝ) contDiffAt_const
    apply ContDiffAt.congr_of_eventuallyEq _ (hEq.mono fun _ h => h.1)
    exact ContDiffAt.sum (s := Finset.univ) fun i _ => ContDiffAt.sum (s := Finset.univ) fun j _ =>
      (hc i j).smul (hw (e i,0) (e j,0))
  · intro i
    have hρ : ContDiffAt ℝ ∞ (fun z : E × ℝ => chartVolumeDensity (G z.1)) p :=
      ContDiffAt.comp p (g := chartVolumeDensity) (f := fun z : E × ℝ => G z.1)
        (chartVolumeDensity_smooth hs (chart_positive hG.2.1 x hp.1)) hg
    let δ := ((Module.finBasis ℝ E).coord i).toContinuousLinearMap
    exact hρ.mul (δ.contDiff.contDiffAt.comp p hJ)

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
