import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSourceChange

/-!
A target isometry acts on the local heat equation. The chart calculation
of HeatIsometryAction is used pointwise, without a global flow or its
energy densities.
-/
noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open CompactRealFormMetricDescent

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

variable {E Y F : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]

namespace SpatialEquation

private def localAction (L : Y → Y) (q y : Y) (z : F) : F :=
  chartAt F y (L ((chartAt F q).symm z))

private theorem localSmooth {L : Y → Y} {q y : Y}
    (hl : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ L)
    {z : F} (hz : z ∈ (chartAt F q).target)
    (hy : L ((chartAt F q).symm z) ∈ (chartAt F y).source) :
    ContDiffAt ℝ ∞ (localAction L q y) z := by
  have ha : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F q).symm z :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt F q).open_target.mem_nhds hz)
  have hb : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F y) (L ((chartAt F q).symm z)) :=
    contMDiffOn_chart.contMDiffAt ((chartAt F y).open_source.mem_nhds hy)
  exact contMDiffAt_iff_contDiffAt.mp (hb.comp z ((hl _).comp z ha))

private theorem localMetric {h : Y → Bil F} {L : Y → Y} {q y : Y}
    (hl : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ L)
    (hinv : ∀ r : Y, ∀ v w : F,
      h (L r) (chartDifferential F F L r v) (chartDifferential F F L r w) = h r v w)
    {z : F} (hz : z ∈ (chartAt F q).target)
    (hy : L ((chartAt F q).symm z) ∈ (chartAt F y).source) :
    let f := localAction L q y
    ∀ v w, metricInChart h q z v w =
      metricInChart h y (f z) (fderiv ℝ f z v) (fderiv ℝ f z w) := by
  let f := localAction (F:=F) L q y
  let r := (chartAt F q).symm z
  let c := chartAt F r ∘ (chartAt F q).symm
  let d := chartAt F (L r) ∘ (chartAt F y).symm
  let k := localAction (F:=F) L r (L r)
  have hr : r ∈ (chartAt F q).source := (chartAt F q).map_target hz
  have hu : chartAt F q r = z := (chartAt F q).right_inv hz
  have hc : HasFDerivAt c (tangentCoordChange 𝓘(ℝ,F) q r r) z := by
    have e := chartChange_hasFDerivAt hr (mem_chart_source F r)
    rw [hu] at e
    exact e
  have hd : HasFDerivAt d (tangentCoordChange 𝓘(ℝ,F) y (L r) (L r)) (f z) :=
    chartChange_hasFDerivAt hy (mem_chart_source F (L r))
  have hk : HasFDerivAt k (chartDifferential F F L r) (c z) := by
    have e := mem_chart_source F r
    have hL : L ((chartAt F r).symm (chartAt F r r)) ∈ (chartAt F (L r)).source := by
      rw [(chartAt F r).left_inv e]
      exact mem_chart_source F _
    exact ((localSmooth hl ((chartAt F r).map_source e) hL).differentiableAt (by simp)).hasFDerivAt
  have hf : DifferentiableAt ℝ f z := (localSmooth hl hz hy).differentiableAt (by simp)
  have he : d ∘ f =ᶠ[𝓝 z] k ∘ c := by
    have hn := (chartAt F q).continuousAt_symm hz
    have hr' := hn ((chartAt F r).open_source.mem_nhds (mem_chart_source F r))
    have hy' := ((hl _).continuousAt.comp hn) ((chartAt F y).open_source.mem_nhds hy)
    filter_upwards [hr',hy'] with t ht ht'
    change L ((chartAt F q).symm t) ∈ (chartAt F y).source at ht'
    change (chartAt F q).symm t ∈ (chartAt F r).source at ht
    simp only [d,c,k,f,localAction,Function.comp_apply,(chartAt F y).left_inv ht',
      (chartAt F r).left_inv ht]
  have e := (hd.comp z hf.hasFDerivAt).unique ((hk.comp z hc).congr_of_eventuallyEq he)
  have de (v : F) : tangentCoordChange 𝓘(ℝ,F) y (L r) (L r) (fderiv ℝ f z v) =
      chartDifferential F F L r (tangentCoordChange 𝓘(ℝ,F) q r r v) :=
    DFunLike.congr_fun e v
  dsimp only
  intro v w
  have m := metricInChart_apply h hr v w
  rw [hu] at m
  change metricInChart h q z v w =
    metricInChart h y (chartAt F y (L r)) (fderiv ℝ f z v) (fderiv ℝ f z w)
  rw [m,metricInChart_apply h hy,de,de,hinv]

private theorem actionChristoffel [FiniteDimensional ℝ F] {h : Y → Bil F}
    {L : Y → Y} {q y : Y} (hh : IsSmoothRiemannianMetric F h)
    (hl : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ L)
    (hinv : ∀ r : Y, ∀ v w : F,
      h (L r) (chartDifferential F F L r v) (chartDifferential F F L r w) = h r v w)
    (hy : L q ∈ (chartAt F y).source) :
    let f := localAction (F:=F) L q y
    let z := chartAt F q q
    ∀ v, fderiv ℝ (fderiv ℝ f) z v v +
      metricChristoffel (metricInChart h y) (f z) (fderiv ℝ f z v) (fderiv ℝ f z v) =
      fderiv ℝ f z (metricChristoffel (metricInChart h q) z v v) := by
  let f := localAction (F:=F) L q y
  let z := chartAt F q q
  have hq := mem_chart_source F q
  have hz : z ∈ (chartAt F q).target := (chartAt F q).map_source hq
  have h₀ : (chartAt F q).symm z = q := (chartAt F q).left_inv hq
  have h₁ : f z = chartAt F y (L q) := by
    unfold f localAction
    rw [h₀]
  have hs : L ((chartAt F q).symm z) ∈ (chartAt F y).source := by rw [h₀]; exact hy
  have hf : ContDiffAt ℝ ∞ f z := localSmooth hl hz hs
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hf.fderiv_right (by simp)
  have he : ∀ᶠ x in 𝓝 z, ∀ v w, metricInChart h q x v w =
      metricInChart h y (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) := by
    have hn := ((hl _).continuousAt.comp ((chartAt F q).continuousAt_symm hz))
    filter_upwards [(chartAt F q).open_target.mem_nhds hz,
      hn ((chartAt F y).open_source.mem_nhds hs)] with x hx hx'
    exact localMetric (q:=q) (y:=y) hl hinv hx hx'
  have hi : Function.Injective (fderiv ℝ f z) := by
    intro v w e
    apply metricInChart_injective h hh.2.1 hq
    apply ContinuousLinearMap.ext
    intro b
    rw [he.self_of_nhds v b, he.self_of_nhds w b, e]
  have hu : Function.Surjective (fderiv ℝ f z) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ f z).toLinearMap)).mp hi
  have hm : DifferentiableAt ℝ (metricInChart h y) (f z) := by
    rw [h₁]
    exact (metricInChart_smooth hh y _ hy).differentiableAt (by simp)
  have hm' : (metricInChart h y (f z)).IsInvertible := by
    rw [h₁]
    exact metricInChart_isInvertible h hh.2.1 hy
  dsimp only
  intro v
  have e := tangentChange_spray_of_metric (p := (z,v)) (f:=f)
    ((metricInChart_at_center hh q).differentiableAt (by simp)) hm
    (hf.differentiableAt (by simp)) (hd.differentiableAt (by simp)) he
    (fun _ _ => hh.1 _ _ _) hm'.injective hu (hf.isSymmSndFDerivAt (by simp))
    (isMetricChristoffelAt_metricChristoffel (metricInChart_isInvertible h hh.2.1 hq))
    (isMetricChristoffelAt_metricChristoffel hm')
  rw [tangentChange_sprayInChart _ (hf.differentiableAt (by simp))
    (hd.differentiableAt (by simp))] at e
  have eq := congrArg Prod.snd e
  change fderiv ℝ (fderiv ℝ f) z v v -
    fderiv ℝ f z (metricChristoffel (metricInChart h q) z v v) =
    -(metricChristoffel (metricInChart h y) (f z) (fderiv ℝ f z v) (fderiv ℝ f z v)) at eq
  rw [sub_eq_iff_eq_add] at eq
  change fderiv ℝ (fderiv ℝ f) z v v + _ = _
  rw [eq]
  abel

private theorem hessian_map {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {D D' : F → F →L[ℝ] F →L[ℝ] F}
    {v v' : E → F} {f : F → F} {z : E}
    (hv : ContDiffAt ℝ ∞ v z) (hf : ContDiffAt ℝ ∞ f (v z))
    (he : v' =ᶠ[𝓝 z] f ∘ v)
    (hc : ∀ w, fderiv ℝ (fderiv ℝ f) (v z) w w +
      D' (f (v z)) (fderiv ℝ f (v z) w) (fderiv ℝ f (v z) w) =
      fderiv ℝ f (v z) (D (v z) w w)) (b : E) :
    covHess Γ D' v' z b b = fderiv ℝ f (v z) (covHess Γ D v z b b) := by
  have hd : fderiv ℝ v' =ᶠ[𝓝 z] (fun x => (fderiv ℝ f (v x)).comp (fderiv ℝ v x)) := by
    have hv' := (hv.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
    have hf' := (hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [he.fderiv (𝕜:=ℝ),hv',hv.continuousAt.eventually hf'] with x e h₁ h₂
    rw [e]
    exact fderiv_comp _ (h₂.differentiableAt (by simp)) (h₁.differentiableAt (by simp))
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ f) (v z) := hf.fderiv_right (by simp)
  have hdv : ContDiffAt ℝ ∞ (fderiv ℝ v) z := hv.fderiv_right (by simp)
  have d := (((hdf.differentiableAt (by simp)).hasFDerivAt.comp z
    (hv.differentiableAt (by simp)).hasFDerivAt).clm_comp
      (hdv.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hd
  have dd : fderiv ℝ (fderiv ℝ v') z b b =
      fderiv ℝ f (v z) (fderiv ℝ (fderiv ℝ v) z b b) +
      fderiv ℝ (fderiv ℝ f) (v z) (fderiv ℝ v z b) (fderiv ℝ v z b) := by
    rw [d.fderiv]
    rfl
  unfold covHess
  rw [dd,hd.self_of_nhds,he.self_of_nhds]
  simp only [Function.comp_apply,ContinuousLinearMap.comp_apply,map_sub,map_add]
  rw [add_assoc,hc]

/-- A smooth metric-preserving target map carries the local heat
equation in the centered chart to the same equation in any admissible
chart of the image. No inverse of the target map is required. -/
theorem target_isometry [FiniteDimensional ℝ F] {G : E → Bil E}
    {h : Y → Bil F} (hh : IsSmoothRiemannianMetric F h)
    {L : Y → Y} (hl : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ L)
    (hi : ∀ q : Y, ∀ v w : F,
      h (L q) (chartDifferential F F L q v) (chartDifferential F F L q w) = h q v w)
    {u : E × ℝ → Y} {z : E × ℝ} (hu : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,F) ∞ u z)
    {y : Y} (hy : L (u z) ∈ (chartAt F y).source)
    (he : SpatialEquation G (metricChristoffel (metricInChart h (u z)))
      (chartAt F (u z) ∘ u) z) :
    SpatialEquation G (metricChristoffel (metricInChart h y)) (chartAt F y ∘ L ∘ u) z := by
  let q := u z
  let f := localAction (F := F) L q y
  let v := chartAt F q ∘ u
  let v' := chartAt F y ∘ L ∘ u
  let Γ := productChristoffel (metricChristoffel G)
  let D := metricInChart h q
  let D' := metricInChart h y
  have hq : q ∈ (chartAt F q).source := mem_chart_source F q
  have hvz : v z ∈ (chartAt F q).target := (chartAt F q).map_source hq
  have hL : L ((chartAt F q).symm (v z)) ∈ (chartAt F y).source := by
    rw [show v z = chartAt F q q from rfl, (chartAt F q).left_inv hq]
    exact hy
  have hv : ContDiffAt ℝ ∞ v z := by
    have e : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F q) q :=
      contMDiffOn_chart.contMDiffAt ((chartAt F q).open_source.mem_nhds hq)
    exact contMDiffAt_iff_contDiffAt.mp (e.comp z hu)
  have hf : ContDiffAt ℝ ∞ f (v z) := localSmooth hl hvz hL
  have heq : v' =ᶠ[𝓝 z] f ∘ v := by
    filter_upwards [hu.continuousAt ((chartAt F q).open_source.mem_nhds hq)] with w hw
    change u w ∈ (chartAt F q).source at hw
    simp only [v', v, Function.comp_apply, f, localAction, (chartAt F q).left_inv hw]
  obtain ⟨c,hc,hu'⟩ := he
  refine ⟨c,hc,?_⟩
  change fderiv ℝ v' z (0,1) =
    ∑ i, covHess Γ (metricChristoffel D') v' z (c i,0) (c i,0)
  change fderiv ℝ v z (0,1) =
    ∑ i, covHess Γ (metricChristoffel D) v z (c i,0) (c i,0) at hu'
  rw [heq.fderiv_eq, fderiv_comp z (hf.differentiableAt (by simp))
    (hv.differentiableAt (by simp)), ContinuousLinearMap.comp_apply, hu', map_sum]
  exact Finset.sum_congr rfl fun i _ => (hessian_map (Γ := Γ) (D := metricChristoffel D)
    (D' := metricChristoffel D') hv hf heq
    (actionChristoffel (q := q) (y := y) hh hl hi hy) (c i,0)).symm

/-- The source coordinates on both sides may be arbitrary. Only membership
in the chosen charts is needed at the point of the equation. -/
theorem source_isometry_chart [FiniteDimensional ℝ F] {h : Y → Bil F}
    (hh : IsSmoothRiemannianMetric F h)
    {L : Y → Y} (hl : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ L)
    (hi : ∀ q : Y, ∀ a b : F,
      h (L q) (chartDifferential F F L q a) (chartDifferential F F L q b) = h q a b)
    {x y : Y} {z : F × ℝ} (hz : z.1 ∈ (chartAt F x).target)
    (hy : L ((chartAt F x).symm z.1) ∈ (chartAt F y).source)
    (v : F × ℝ → E) (Λ : E → E →L[ℝ] E →L[ℝ] E)
    (hv : ContDiffAt ℝ ∞ v (chartAt F y (L ((chartAt F x).symm z.1)),z.2))
    (he : SpatialEquation (metricInChart h y) Λ v
      (chartAt F y (L ((chartAt F x).symm z.1)),z.2)) :
    SpatialEquation (metricInChart h x) Λ
      (fun w : F × ℝ => v (chartAt F y (L ((chartAt F x).symm w.1)),w.2)) z := by
  let φ := localAction (F := F) L x y
  have hm : ∀ᶠ r in 𝓝 z.1, ∀ a b, metricInChart h x r a b =
      metricInChart h y (φ r) (fderiv ℝ φ r a) (fderiv ℝ φ r b) := by
    have hn := ((hl _).continuousAt.comp ((chartAt F x).continuousAt_symm hz))
    filter_upwards [(chartAt F x).open_target.mem_nhds hz,
      hn ((chartAt F y).open_source.mem_nhds hy)] with r hr hr'
    exact localMetric (q := x) (y := y) hl hi hr hr'
  have hG : ContDiffAt ℝ ∞ (metricInChart h x) z.1 := by
    have hd := metricInChart_smooth hh x _ ((chartAt F x).map_target hz)
    rw [(chartAt F x).right_inv hz] at hd
    exact hd
  exact source_isometry (G := metricInChart h x) (H := metricInChart h y)
    (φ := φ) (z := z) (localSmooth hl hz hy) hG (metricInChart_smooth hh y _ hy)
    (fun _ _ => hh.1 _ _ _) (chart_positive hh.2.1 x hz) hm v Λ hv he

end SpatialEquation
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
