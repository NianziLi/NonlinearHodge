import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatTestedEnergy
import NonlinearBKNMorphism.Analysis.HarmonicMaps.LiftedMetricAndVolume
import NonlinearBKNMorphism.Geometry.Coverings.UniversalDeck

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (chartD transition)
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open CompactRealFormMetricDescent
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

section Maps
variable {X E Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]
    {g : X → Bil E} {h : Y → Bil F} {u : X × ℝ → Y} {a b : X × ℝ → ℝ}

/-- The space-time representation in any fixed pair of charts. -/
def chartFlow (u : X × ℝ → Y) (x : X) (y : Y) (p : E × ℝ) : F :=
  chartAt F y (u ((chartAt E x).symm p.1,p.2))

private theorem chartFlow_smooth (H : MetricHeatFlow g h u a b)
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


private lemma actionDiff {L : Y → Y} (hL : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ L) (q : Y) :
    HasFDerivAt (fun z => chartAt F (L q) (L ((chartAt F q).symm z)))
      (chartDifferential F F L q) (chartAt F q q) := by
  have he : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F q).symm (chartAt F q q) :=
    contMDiffOn_chart_symm.contMDiffAt
      ((chartAt F q).open_target.mem_nhds ((chartAt F q).map_source (mem_chart_source F q)))
  have hs : L ((chartAt F q).symm (chartAt F q q)) ∈ (chartAt F (L q)).source := by
    rw [(chartAt F q).left_inv (mem_chart_source F q)]
    exact mem_chart_source F _
  have hc : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F (L q))
      (L ((chartAt F q).symm (chartAt F q q))) :=
    contMDiffOn_chart.contMDiffAt ((chartAt F (L q)).open_source.mem_nhds hs)
  have hf := hc.comp (chartAt F q q) ((hL _).comp (chartAt F q q) he)
  exact ((contMDiffAt_iff_contDiffAt.mp hf).differentiableAt (by simp)).hasFDerivAt

/-- Move both the spatial and temporal slots of the flow to the preferred
charts at a point upstairs and its image, after changing the lift by δ. -/
theorem chartFlow_change (H : MetricHeatFlow g h u a b)
    {δ : X → X} (hc : Continuous δ)
    (hc' : ∀ r s, chartAt E (δ r) (δ s) = chartAt E r s)
    {L : Y → Y} (hL : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ L)
    (he : ∀ r t, t ∈ Ioo (-1:ℝ) 1 → u (δ r,t) = L (u (r,t)))
    (x : X) (y : Y) {z : E} {t : ℝ} (hz : z ∈ (chartAt E x).target)
    (ht : t ∈ Ioo (-1:ℝ) 1) (hy : u ((chartAt E x).symm z,t) ∈ (chartAt F y).source) :
    let r := (chartAt E x).symm z
    let q := u (r,t)
    ∀ w : E, ∀ s : ℝ,
      fderiv ℝ (chartFlow u (δ r) (L q)) (chartAt E (δ r) (δ r),t) (chartD x z w,s) =
        chartDifferential F F L q (tangentCoordChange 𝓘(ℝ,F) y q q
          (fderiv ℝ (chartFlow u x y) (z,t) (w,s))) := by
  intro r q
  let P := fun p : E × ℝ => ((chartAt E x).symm p.1,p.2)
  let K := fun p : E × ℝ => (transition x r p.1,p.2)
  let B := chartAt F q ∘ (chartAt F y).symm
  let A := fun v => chartAt F (L q) (L ((chartAt F q).symm v))
  let v : E × ℝ → F := chartFlow u x y
  let v' : E × ℝ → F := chartFlow u (δ r) (L q)
  let p := (z,t)
  let p' := (chartAt E (δ r) (δ r),t)
  have hk : K p = p' := Prod.ext (hc' r r).symm rfl
  have hP : ContinuousAt P p :=
    (((chartAt E x).continuousAt_symm hz).comp continuousAt_fst).prodMk continuousAt_snd
  have hu : ContinuousAt (u ∘ P) p :=
    (H.smooth.continuousOn.continuousAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _,ht⟩)).comp hP
  have hEq : v' ∘ K =ᶠ[𝓝 p] A ∘ B ∘ v := by
    have hδ : ContinuousAt (fun w => δ (P w).1) p :=
      hc.continuousAt.comp (continuousAt_fst.comp hP)
    filter_upwards [hδ ((chartAt E (δ r)).open_source.mem_nhds (mem_chart_source E (δ r))),
      hu ((chartAt F y).open_source.mem_nhds hy),
      hu ((chartAt F q).open_source.mem_nhds (mem_chart_source F q)),
      continuousAt_snd (p := p) (isOpen_Ioo.mem_nhds ht)] with w hw hw₁ hw₂ hw₃
    change δ ((chartAt E x).symm w.1) ∈ (chartAt E (δ r)).source at hw
    change u ((chartAt E x).symm w.1,w.2) ∈ (chartAt F y).source at hw₁
    change u ((chartAt E x).symm w.1,w.2) ∈ (chartAt F q).source at hw₂
    simp only [v',v,K,A,B,Function.comp_apply,chartFlow,transition,← hc' r,
      (chartAt E (δ r)).left_inv hw,(chartAt F y).left_inv hw₁,
      (chartAt F q).left_inv hw₂, he _ _ hw₃]
  have hK₀ : HasFDerivAt (transition x r) (chartD x z) z := by
    have hchange := chartChange_hasFDerivAt ((chartAt E x).map_target hz) (mem_chart_source E r)
    rw [(chartAt E x).right_inv hz] at hchange
    exact hchange.differentiableAt.hasFDerivAt
  have hK₁ : HasFDerivAt (transition x r) (chartD x z) (Prod.fst p) := hK₀
  have hK₂ := hK₁.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have hK : HasFDerivAt K (((chartD x z).comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
      (ContinuousLinearMap.snd ℝ E ℝ)) p :=
    hK₂.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hy' : u ((chartAt E (δ r)).symm p'.1,p'.2) ∈ (chartAt F (L q)).source := by
    change u ((chartAt E (δ r)).symm (chartAt E (δ r) (δ r)),t) ∈ _
    rw [(chartAt E (δ r)).left_inv (mem_chart_source _ _), he _ _ ht]
    exact mem_chart_source F (L q)
  have hv' : DifferentiableAt ℝ v' p' :=
    (chartFlow_smooth H (δ r) (L q) (p := p')
      ⟨(chartAt E (δ r)).map_source (mem_chart_source E _),ht⟩ hy').1.differentiableAt (by simp)
  have hv : DifferentiableAt ℝ v p :=
    (chartFlow_smooth H x y (p := p) ⟨hz,ht⟩ hy).1.differentiableAt (by simp)
  have hB : HasFDerivAt B (tangentCoordChange 𝓘(ℝ,F) y q q) (v p) :=
    chartChange_hasFDerivAt hy (mem_chart_source F q)
  have hA : HasFDerivAt A (chartDifferential F F L q) (B (v p)) := by
    change HasFDerivAt A _ (chartAt F q ((chartAt F y).symm (chartAt F y q)))
    rw [(chartAt F y).left_inv hy]
    exact actionDiff hL q
  have hleft : HasFDerivAt v' (fderiv ℝ v' p') (K p) := by
    rw [hk]
    exact hv'.hasFDerivAt
  have hright := hA.comp p (hB.comp p hv.hasFDerivAt)
  have hr := (hleft.comp p hK).unique (hright.congr_of_eventuallyEq hEq)
  exact fun w s => DFunLike.congr_fun hr (w,s)

/-- The current in the preferred pointwise coordinates, using the
metric tensors themselves at the two center points. -/
def pointCurrent (g : X → Bil E) (h : Y → Bil F) (u : X × ℝ → Y)
    (r : X) (t : ℝ) : E :=
  heatCurrent (fun _ => g r) (fun _ => h (u (r,t)))
    (chartFlow u r (u (r,t))) (chartAt E r r,t)

variable [FiniteDimensional ℝ E]

theorem pointCurrent_change (H : MetricHeatFlow g h u a b)
    (hG : IsSmoothRiemannianMetric E g)
    {δ : X → X} (hc : Continuous δ)
    (hc' : ∀ r s, chartAt E (δ r) (δ s) = chartAt E r s)
    (hg : ∀ r, g (δ r) = g r)
    {L : Y → Y} (hL : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ L)
    (hiso : ∀ r v w, h (L r) (chartDifferential F F L r v) (chartDifferential F F L r w) =
      h r v w)
    (he : ∀ r t, t ∈ Ioo (-1:ℝ) 1 → u (δ r,t) = L (u (r,t)))
    (x : X) (y : Y) {z : E} {t : ℝ} (hz : z ∈ (chartAt E x).target)
    (ht : t ∈ Ioo (-1:ℝ) 1) (hy : u ((chartAt E x).symm z,t) ∈ (chartAt F y).source) :
    chartD x z (heatCurrent (metricInChart g x) (metricInChart h y)
      (chartFlow u x y) (z,t)) = pointCurrent g h u (δ ((chartAt E x).symm z)) t := by
  let r := (chartAt E x).symm z
  let q := u (r,t)
  let p := (z,t)
  let p' := (chartAt E (δ r) (δ r),t)
  let G := metricInChart g x
  let D := metricInChart h y
  let v : E × ℝ → F := chartFlow u x y
  let v' : E × ℝ → F := chartFlow u (δ r) (L q)
  have hr : r ∈ (chartAt E x).source := (chartAt E x).map_target hz
  have hr' : chartAt E x r = z := (chartAt E x).right_inv hz
  have hd : chartD x z = tangentCoordChange 𝓘(ℝ,E) x r r := by
    have hD := (chartChange_hasFDerivAt hr (mem_chart_source E r)).fderiv
    rw [hr'] at hD
    exact hD
  have hs : Function.Surjective (chartD x z) := by
    rw [hd]
    exact (chartTransition_leftInverse (mem_chart_source E r) hr).surjective
  have hgi : (G p.1).IsInvertible := by
    have hi := metricInChart_isInvertible g hG.2.1 hr
    rw [hr'] at hi
    exact hi
  have hgj : (g (δ r)).IsInvertible := by
    obtain ⟨e,hf⟩ := spatialFrame_exists (g := fun _ : E => g (δ r)) (x := z)
      (hG.1 _) (hG.2.1 _)
    exact hf.metricInvertible (hG.1 _)
  have hsrc (V W : E) : g (δ r) (chartD x z V) (chartD x z W) = G p.1 V W := by
    have h' := metricInChart_apply g hr V W
    rw [hr'] at h'
    rw [hg,hd]
    exact h'.symm
  have hdv := chartFlow_change H hc hc' hL he x y hz ht hy
  have ht₀ := hdv 0 1
  rw [map_zero] at ht₀
  have htgt (w : E) :
      h (L q) (flowVelocity v' p') (spatialDifferential v' p' (chartD x z w)) =
        D (v p) (flowVelocity v p) (spatialDifferential v p w) := by
    change h (L q) (fderiv ℝ v' p' (0,1)) (fderiv ℝ v' p' (chartD x z w,0)) =
      metricInChart h y (chartAt F y q) (fderiv ℝ v p (0,1)) (fderiv ℝ v p (w,0))
    rw [ht₀,hdv w 0,hiso,metricInChart_apply h hy]
  have hpoint : pointCurrent g h u (δ r) t =
      heatCurrent (fun _ => g (δ r)) (fun _ => h (L q)) v' p' := by
    unfold pointCurrent
    rw [he _ _ ht]
  rw [hpoint]
  apply hgj.injective
  apply ContinuousLinearMap.ext
  intro W
  obtain ⟨w,rfl⟩ := hs W
  rw [hsrc, heatCurrent_pair (g := G) (p := p) hgi D v w,
    heatCurrent_pair (g := fun _ => g (δ r)) (p := p') hgj (fun _ => h (L q)) v']
  exact (htgt w).symm

end Maps

universe u
variable {S : ComplexManifold.{u}} {D : Type u} [TopologicalSpace D] {π : D → S.carrier}
  [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [SimplyConnectedSpace D] [LocallyPathConnectedSpace S.carrier]
  {Y F : Type*} [TopologicalSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]

/-- Equivariance under isometries makes the spatial current independent
of the lift and of both charts, in the preferred coordinates downstairs. -/
theorem liftedHeatCurrent (hπ : IsCoveringMap π) (surj : Function.Surjective π) :
    letI : ChartedSpace S.model D := liftedChartedSpace (S := S) hπ.isLocalHomeomorph
    letI := LiftedSource.realManifold (S := S) hπ
    ∀ {om : S.carrier → Bil S.model}, IsKahler om →
    ∀ {h : Y → Bil F} {u : D × ℝ → Y} {a b : D × ℝ → ℝ},
    MetricHeatFlow (LiftedSource.metric (S := S) π om) h u a b →
    (∀ γ : deckGroup π, ∃ L : Y → Y, ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ L ∧
      (∀ r v w, h (L r) (chartDifferential F F L r v) (chartDifferential F F L r w) = h r v w) ∧
      ∀ x t, t ∈ Ioo (-1:ℝ) 1 → u (γ • x,t) = L (u (x,t))) →
    ∀ t ∈ Ioo (-1:ℝ) 1, ∃ J : S.carrier → S.model,
      ∀ (x : D) (y : Y) (z : S.model), z ∈ (chartAt S.model x).target →
      u ((chartAt S.model x).symm z,t) ∈ (chartAt F y).source →
      chartD x z (heatCurrent (metricInChart (LiftedSource.metric (S := S) π om) x)
        (metricInChart h y) (chartAt F y ∘ u ∘ fun w => ((chartAt S.model x).symm w.1,w.2))
        (z,t)) = J (π ((chartAt S.model x).symm z)) := by
  let : ChartedSpace S.model D := liftedChartedSpace (S := S) hπ.isLocalHomeomorph
  let : IsManifold 𝓘(ℝ,S.model) ∞ D := LiftedSource.realManifold (S := S) hπ
  let : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model
  intro om hom h u a b H he t ht
  let g := LiftedSource.metric (S := S) π om
  choose R hR using surj
  refine ⟨fun s => pointCurrent g h u (R s) t, ?_⟩
  intro x y z hz hy
  let r := (chartAt S.model x).symm z
  obtain ⟨γ,hγ⟩ := deckGroup_transitive hπ r (R (π r)) (hR (π r)).symm
  obtain ⟨L,hL,hiso,heq⟩ := he γ
  let δ := fun d : D => γ • d
  have hc (w s : D) : chartAt S.model (δ w) (δ s) = chartAt S.model w s := by
    rw [LiftedSource.chart_eq (S := S) hπ, LiftedSource.chart_eq (S := S) hπ w]
    rw [show π (δ w) = _ from deckGroup_preserves π γ w,
      show π (δ s) = _ from deckGroup_preserves π γ s]
  have hg (d : D) : g (δ d) = g d := by
    unfold g LiftedSource.metric
    rw [show π (δ d) = π d from deckGroup_preserves π γ d]
  have h₀ := pointCurrent_change H (LiftedSource.metric_smooth (S := S) hπ hom)
    (δ := δ) γ.property.1 hc hg hL hiso heq x y hz ht hy
  exact h₀.trans (congrArg (fun s => pointCurrent g h u s t) hγ)

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
