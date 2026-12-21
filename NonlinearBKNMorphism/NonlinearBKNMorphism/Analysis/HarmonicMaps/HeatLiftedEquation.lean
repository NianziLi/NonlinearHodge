import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatTargetAction
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrameNaturality
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatPatchCover
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatDensityDescent

/-!
# The heat equation from one lift of each coordinate ball

Each point lies over a ball of the partition. A deck transformation
connects that point with the chosen lift. Applying the target isometry
and precomposing by the inverse deck isometry gives the equation in
arbitrary source and target charts.
-/
noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
open CompactRealFormMetricDescent Parabolic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S D Y : Type*} [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace Y]
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E S] [ChartedSpace E D]
    [ChartedSpace F Y] {π : D → S} {f : D → Y} {g : D → Bil E} {h : Y → Bil F}
    {I : Set ℝ} {u : D × ℝ → Y}

namespace HeatCover

private lemma germ {G : E → Bil E} {Λ : F → F →L[ℝ] F →L[ℝ] F}
    {v v' : E × ℝ → F} {z : E × ℝ} (he : SpatialEquation G Λ v z)
    (h : v =ᶠ[𝓝 z] v') : SpatialEquation G Λ v' z := by
  obtain ⟨c,hc,he⟩ := he
  refine ⟨c,hc,?_⟩
  simp only [covHess, ← h.self_of_nhds, ← h.fderiv_eq (𝕜 := ℝ),
    ← (h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
  exact he

private lemma covered (P : HeatCover E F π f) (s : S) :
    ∃ i : Fin P.count, s ∈ (P.patch i).region (P.patch i).r := by
  obtain ⟨i,hi⟩ : ∃ i : Fin P.count, P.χ i s ≠ 0 := by
    by_contra! h
    have e := P.sum s
    simp [h] at e
  exact ⟨i,P.inner i (subset_tsupport _ (show s ∈ Function.support (P.χ i) from hi))⟩

variable [IsManifold 𝓘(ℝ,E) ∞ D]

private lemma smooth_lift (ho : IsOpen I)
    (hu : ContMDiffOn ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,F) ∞ u (univ ×ˢ I))
    {x : D} {s : E} {t : ℝ} (hs : s ∈ (chartAt E x).target) (ht : t ∈ I) :
    ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,F) ∞
      (fun w : E × ℝ => u ((chartAt E x).symm w.1,w.2)) (s,t) := by
  let z := (s,t)
  let P := fun w : E × ℝ => ((chartAt E x).symm w.1,w.2)
  have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x).symm z.1 :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds hs)
  have h₁ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,E) ∞ Prod.fst z :=
    contMDiffAt_iff_contDiffAt.mpr contDiff_fst.contDiffAt
  have h₂ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,ℝ) ∞ Prod.snd z :=
    contMDiffAt_iff_contDiffAt.mpr contDiff_snd.contDiffAt
  have hP : ContMDiffAt 𝓘(ℝ,E × ℝ) ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) ∞ P z :=
    (he.comp z h₁).prodMk h₂
  exact (hu.contMDiffAt ((isOpen_univ.prod ho).mem_nhds ⟨mem_univ _,ht⟩)).comp z hP

variable {Γ : Type*} [Group Γ] [MulAction Γ D]

private lemma deck_isometry [ContinuousConstSMul Γ D] (hπ : SheetCharts E π)
    (hd : ∀ (γ : Γ) (d : D), π (γ • d) = π d)
    (hdeck : ∀ (γ : Γ) d a b, g (γ • d) (chartDifferential E E (fun x => γ • x) d a)
      (chartDifferential E E (fun x => γ • x) d b) = g d a b)
    (γ : Γ) : HeatIsometry g (fun d => γ • d) := by
  refine ⟨?_, hdeck γ⟩
  intro d
  have he (r : D) : chartAt E (γ • d) (γ • r) = chartAt E d r := by
    rw [hπ.1, hπ.1 d r, hd, hd]
  have hm : γ • d ∈ (chartAt E (γ • d)).source := mem_chart_source E _
  have h₀ : chartAt E d d ∈ (chartAt E (γ • d)).target :=
    he d ▸ (chartAt E (γ • d)).map_source hm
  have h₁ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E d) d :=
    contMDiffOn_chart.contMDiffAt ((chartAt E d).open_source.mem_nhds (mem_chart_source E d))
  have h₂ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E (γ • d)).symm (chartAt E d d) :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E (γ • d)).open_target.mem_nhds h₀)
  apply (h₂.comp d h₁).congr_of_eventuallyEq
  filter_upwards [(continuous_const_smul γ : Continuous (fun p : D => γ • p)).continuousAt
    ((chartAt E (γ • d)).open_source.mem_nhds hm)] with r hr
  change γ • r = (chartAt E (γ • d)).symm (chartAt E d r)
  rw [← he r,(chartAt E (γ • d)).left_inv hr]

variable [IsManifold 𝓘(ℝ,F) ∞ Y] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- An equivariant solution checked on one lift of each patch solves
the heat equation everywhere, in all charts, when both actions are isometric. -/
theorem liftedEquation_of_isometry (P : HeatCover E F π f) (L : Γ → Y → Y)
    (ht : ∀ a b : D, π b = π a → ∃ γ : Γ, γ • a = b)
    (hg : IsSmoothRiemannianMetric E g)
    (hdeck : ∀ γ : Γ, HeatIsometry g (fun d => γ • d))
    (hh : IsSmoothRiemannianMetric F h) (hl : ∀ γ, HeatIsometry h (L γ))
    (ho : IsOpen I) (hu : ContMDiffOn ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,F) ∞ u (univ ×ˢ I))
    (he : ∀ (γ : Γ) d t, t ∈ I → u (γ • d,t) = L γ (u (d,t)))
    (hpatch : ∀ i : Fin P.count, let R := P.patch i
      ∀ z : E × ℝ, z.1 ∈ Metric.ball R.center (2 * R.r) → z.2 ∈ I →
        let v := fun w : E × ℝ => u (R.lift w.1,w.2)
        SpatialEquation (metricInChart g R.p) (metricChristoffel (metricInChart h (v z)))
          (chartAt F (v z) ∘ v) z) :
    HeatEquationOn g h u I := by
  intro x y z hz hy
  let d := (chartAt E x).symm z.1
  obtain ⟨i,hi⟩ := P.covered (π d)
  let R := P.patch i
  let a := R.base (π d)
  let p := R.lift a
  have hs : π d ∈ R.region (4 * R.r) :=
    R.regionMono (a := R.r) (b := 4 * R.r) (by linarith only [R.hr]) hi
  have ha : a ∈ (chartAt E R.p).target := (R.region_cover hs).1
  have hb : a ∈ Metric.ball R.center (2 * R.r) :=
    (R.regionMono (a := R.r) (b := 2 * R.r) (by linarith only [R.hr]) hi).2
  obtain ⟨γ,hγ⟩ := ht p d (R.sheet hs).symm
  let σ := fun r : D => γ⁻¹ • r
  have hσ : HeatIsometry g σ := hdeck γ⁻¹
  have hσd : σ d = p := by
    change γ⁻¹ • d = p
    exact (congrArg (fun r : D => γ⁻¹ • r) hγ.symm).trans (inv_smul_smul γ p)
  have hσm : σ d ∈ (chartAt E R.p).source := by
    rw [hσd]
    exact (chartAt E R.p).map_target ha
  have hσa : chartAt E R.p (σ d) = a := by
    rw [hσd]
    exact (chartAt E R.p).right_inv ha
  let v := fun w : E × ℝ => u (R.lift w.1,w.2)
  let v' := chartAt F y ∘ L γ ∘ v
  let Λ := metricChristoffel (metricInChart h y)
  have hv : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,F) ∞ v (a,z.2) := smooth_lift ho hu ha hz.2
  have hy' : L γ (v (a,z.2)) ∈ (chartAt F y).source := by
    change L γ (u (p,z.2)) ∈ _
    rw [← he γ p _ hz.2, hγ]
    exact hy
  have hsol : SpatialEquation (metricInChart g R.p) Λ v' (a,z.2) :=
    SpatialEquation.target_isometry hh (hl γ).smooth (hl γ).metric hv hy'
      (hpatch i (a,z.2) hb hz.2)
  have hv' : ContDiffAt ℝ ∞ v' (a,z.2) := by
    have hch : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F y) (L γ (v (a,z.2))) :=
      contMDiffOn_chart.contMDiffAt ((chartAt F y).open_source.mem_nhds hy')
    exact contMDiffAt_iff_contDiffAt.mp (hch.comp (a,z.2) (((hl γ).smooth _).comp (a,z.2) hv))
  have hs' := SpatialEquation.source_isometry_chart (x := x) (y := R.p) (z := z)
    hg hσ.smooth hσ.metric hz.1 hσm v' Λ
    (by change ContDiffAt ℝ ∞ v' (chartAt E R.p (σ d),z.2); rw [hσa]; exact hv')
    (by change SpatialEquation _ Λ v' (chartAt E R.p (σ d),z.2); rw [hσa]; exact hsol)
  change SpatialEquation (metricInChart g x) Λ
    (fun w : E × ℝ => chartAt F y (u ((chartAt E x).symm w.1,w.2))) z
  refine germ hs' ?_
  have hn : ContinuousAt (fun w : E × ℝ => σ ((chartAt E x).symm w.1)) z :=
    (hσ.smooth _).continuousAt.comp (((chartAt E x).continuousAt_symm hz.1).comp continuousAt_fst)
  filter_upwards [hn ((chartAt E R.p).open_source.mem_nhds hσm),
    (continuousAt_snd : ContinuousAt (fun w : E × ℝ => w.2) z) (ho.mem_nhds hz.2)]
      with w hw hw'
  let r := (chartAt E x).symm w.1
  change σ r ∈ (chartAt E R.p).source at hw
  change chartAt F y (L γ (u ((chartAt E R.p).symm (chartAt E R.p (σ r)),w.2))) =
    chartAt F y (u (r,w.2))
  rw [(chartAt E R.p).left_inv hw, ← he γ (σ r) _ hw', show γ • σ r = r from
    smul_inv_smul γ r]

/-- With lifted source charts, continuity of each deck map and preservation
of the covering projection already give its smoothness. -/
theorem liftedEquation [ContinuousConstSMul Γ D] (P : HeatCover E F π f) (L : Γ → Y → Y)
    (hπ : SheetCharts E π) (hd : ∀ (γ : Γ) (d : D), π (γ • d) = π d)
    (ht : ∀ a b : D, π b = π a → ∃ γ : Γ, γ • a = b)
    (hg : IsSmoothRiemannianMetric E g)
    (hdeck : ∀ (γ : Γ) d a b, g (γ • d) (chartDifferential E E (fun x => γ • x) d a)
      (chartDifferential E E (fun x => γ • x) d b) = g d a b)
    (hh : IsSmoothRiemannianMetric F h) (hl : ∀ γ, HeatIsometry h (L γ))
    (ho : IsOpen I) (hu : ContMDiffOn ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,F) ∞ u (univ ×ˢ I))
    (he : ∀ (γ : Γ) d t, t ∈ I → u (γ • d,t) = L γ (u (d,t)))
    (hpatch : ∀ i : Fin P.count, let R := P.patch i
      ∀ z : E × ℝ, z.1 ∈ Metric.ball R.center (2 * R.r) → z.2 ∈ I →
        let v := fun w : E × ℝ => u (R.lift w.1,w.2)
        SpatialEquation (metricInChart g R.p) (metricChristoffel (metricInChart h (v z)))
          (chartAt F (v z) ∘ v) z) :
    HeatEquationOn g h u I := by
  exact P.liftedEquation_of_isometry L ht hg (deck_isometry hπ hd hdeck)
    hh hl ho hu he hpatch

end HeatCover
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
