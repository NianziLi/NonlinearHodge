import NonlinearBKNMorphism.Analysis.HarmonicMaps.InvariantRiemannianDistance
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {g : M → E →L[ℝ] E →L[ℝ] ℝ} {L : M → M}

local notation "TM" => TangentBundle 𝓘(ℝ,E) M

namespace GeodesicallyComplete

variable (E) in
def mapCoords (L : M → M) (a b : M) : E → E :=
  fun y => chartAt E b (L ((chartAt E a).symm y))

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private lemma smooth_mapCoords (hL : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ L) (a : M) :
    ContDiffAt ℝ ∞ (mapCoords E L a (L a)) (chartAt E a a) := by
  have h := (contMDiffAt_iff.mp (hL a)).2
  exact h.contDiffAt (mem_of_superset univ_mem (fun z _ => ⟨z,rfl⟩))

/-- The differential in arbitrary source and target charts. -/
lemma deriv_mapCoords (hL : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ L) {a b r : M}
    (ha : r ∈ (chartAt E a).source) (hb : L r ∈ (chartAt E b).source) :
    fderiv ℝ (mapCoords E L a b) (chartAt E a r) =
      (tangentCoordChange 𝓘(ℝ,E) (L r) b (L r)).comp
        ((chartDifferential E E L r).comp (tangentCoordChange 𝓘(ℝ,E) a r r)) := by
  let A := chartAt E r ∘ (chartAt E a).symm
  let F := mapCoords E L r (L r)
  let B := chartAt E b ∘ (chartAt E (L r)).symm
  have ea : A (chartAt E a r) = chartAt E r r :=
    congrArg (chartAt E r) ((chartAt E a).left_inv ha)
  have eb : F (A (chartAt E a r)) = chartAt E (L r) (L r) := by
    rw [ea]
    simp only [F, mapCoords, (chartAt E r).left_inv (mem_chart_source E r)]
  have dA := chartChange_hasFDerivAt ha (mem_chart_source E r)
  have dF : HasFDerivAt F (chartDifferential E E L r) (A (chartAt E a r)) := by
    rw [ea]
    exact ((smooth_mapCoords hL r).differentiableAt (by simp)).hasFDerivAt
  have dB : HasFDerivAt B (tangentCoordChange 𝓘(ℝ,E) (L r) b (L r))
      (F (A (chartAt E a r))) := by
    rw [eb]
    exact chartChange_hasFDerivAt (mem_chart_source E (L r)) hb
  apply HasFDerivAt.fderiv
  apply (dB.comp (chartAt E a r) (f := F ∘ A) (dF.comp _ dA)).congr_of_eventuallyEq
  have hs := (chartAt E a).continuousAt_symm ((chartAt E a).map_source ha)
  have hm : (chartAt E r).source ∈ 𝓝 ((chartAt E a).symm (chartAt E a r)) := by
    rw [(chartAt E a).left_inv ha]
    exact (chartAt E r).open_source.mem_nhds (mem_chart_source E r)
  have hn : (chartAt E (L r)).source ∈ 𝓝 (L ((chartAt E a).symm (chartAt E a r))) := by
    rw [(chartAt E a).left_inv ha]
    exact (chartAt E (L r)).open_source.mem_nhds (mem_chart_source E (L r))
  filter_upwards [hs.preimage_mem_nhds hm,
    hs.preimage_mem_nhds (hL.continuous.continuousAt.preimage_mem_nhds hn)] with y hy hz
  simp only [B, F, A, mapCoords, Function.comp_apply, (chartAt E r).left_inv hy,
    (chartAt E (L r)).left_inv hz]

/-- A local isometry pulls back the coordinate metric on a whole neighborhood. -/
private lemma metric_mapCoords (hL : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ L)
    (hi : ∀ q : M, ∀ v w : E, g (L q) (chartDifferential E E L q v)
      (chartDifferential E E L q w) = g q v w) (a : M) :
    ∀ᶠ y in 𝓝 (chartAt E a a), ∀ u v : E,
      metricInChart g a y u v = metricInChart g (L a) (mapCoords E L a (L a) y)
        (fderiv ℝ (mapCoords E L a (L a)) y u) (fderiv ℝ (mapCoords E L a (L a)) y v) := by
  have ha := mem_chart_source E a
  have ht := (chartAt E a).map_source ha
  have hn : (chartAt E (L a)).source ∈ 𝓝 (L ((chartAt E a).symm (chartAt E a a))) := by
    rw [(chartAt E a).left_inv ha]
    exact (chartAt E (L a)).open_source.mem_nhds (mem_chart_source E (L a))
  filter_upwards [(chartAt E a).open_target.mem_nhds ht,
    ((chartAt E a).continuousAt_symm ht).preimage_mem_nhds
      (hL.continuous.continuousAt.preimage_mem_nhds hn)] with y hy hb
  let r := (chartAt E a).symm y
  have hra : r ∈ (chartAt E a).source := (chartAt E a).map_target hy
  have hrb : L r ∈ (chartAt E (L a)).source := hb
  have he : chartAt E a r = y := (chartAt E a).right_inv hy
  have hd := deriv_mapCoords hL hra hrb
  intro u v
  have hu := metricInChart_apply g hra u v
  rw [he] at hd hu
  change metricInChart g a y u v = metricInChart g (L a) (chartAt E (L a) (L r)) _ _
  rw [hu, hd, metricInChart_apply g hrb]
  simp only [ContinuousLinearMap.comp_apply,
    chartTransition_leftInverse (mem_chart_source E (L r)) hrb _, hi]

variable [FiniteDimensional ℝ E]

private lemma spray_mapCoords (h : NPC g) (hL : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ L)
    (hi : ∀ q : M, ∀ v w : E, g (L q) (chartDifferential E E L q v)
      (chartDifferential E E L q w) = g q v w) (a : M) (u : E) :
    fderiv ℝ (tangentChange (mapCoords E L a (L a))) (chartAt E a a, u)
        (sprayInChart (metricChristoffel (metricInChart g a)) (chartAt E a a, u)) =
      sprayInChart (metricChristoffel (metricInChart g (L a)))
        (tangentChange (mapCoords E L a (L a)) (chartAt E a a, u)) := by
  let f := mapCoords E L a (L a)
  have ha := mem_chart_source E a
  have hb := mem_chart_source E (L a)
  have he : f (chartAt E a a) = chartAt E (L a) (L a) := by
    simp only [f, mapCoords, (chartAt E a).left_inv ha]
  have hf : ContDiffAt ℝ ∞ f (chartAt E a a) := smooth_mapCoords hL a
  have hdf := hf.fderiv_right (m := ∞) (by simp)
  have hgb : ContDiffAt ℝ ∞ (metricInChart g (L a)) (f (chartAt E a a)) := by
    rw [he]
    exact h.smooth _ _ hb
  have hs : ∀ v w : E, metricInChart g (L a) (f (chartAt E a a)) v w =
      metricInChart g (L a) (f (chartAt E a a)) w v := by
    rw [he]
    intro v w
    rw [metricInChart_apply g hb, metricInChart_apply g hb]
    exact h.symm _ _ _
  have hj : Function.Injective (metricInChart g (L a) (f (chartAt E a a))) := by
    rw [he]
    exact metricInChart_injective g h.pos hb
  have hsurj : Function.Surjective (fderiv ℝ f (chartAt E a a)) := by
    apply (LinearMap.injective_iff_surjective (f := (chartDifferential E E L a).toLinearMap)).mp
    intro v w
    change chartDifferential E E L a v = chartDifferential E E L a w → v = w
    intro hvw
    by_contra hn
    have hzero : chartDifferential E E L a (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    have hh := hi a (v - w) (v - w)
    rw [hzero, map_zero] at hh
    exact (ne_of_gt (h.pos a _ (sub_ne_zero.mpr hn))) hh.symm
  exact tangentChange_spray_of_metric
    (g := metricInChart g a) (h := metricInChart g (L a))
    (Γ := metricChristoffel (metricInChart g a))
    (Γ' := metricChristoffel (metricInChart g (L a)))
    (f := f) (p := (chartAt E a a, u))
    ((h.smooth a a ha).differentiableAt (by simp)) (hgb.differentiableAt (by simp))
    (hf.differentiableAt (by simp)) (hdf.differentiableAt (by simp))
    (metric_mapCoords hL hi a) hs hj hsurj
    (hf.isSymmSndFDerivAt (by simp))
    (isMetricChristoffelAt_metricChristoffel (metricInChart_isInvertible g h.pos ha))
    (isMetricChristoffelAt_metricChristoffel (metricMap_isInvertible hj))

private def lifted (L : M → M) (z : TM) : TM :=
  ⟨L z.1, chartDifferential E E L z.1 z.2⟩

omit [FiniteDimensional ℝ E] in
private lemma continuous_lifted (hL : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ L) :
    Continuous (lifted (E := E) L) := by
  have he : lifted (E := E) L = tangentMap 𝓘(ℝ,E) 𝓘(ℝ,E) L := by
    funext z
    exact congrArg (fun v : E => init (L z.1) v) (chartDifferential_eq_mfderiv hL z.1 z.2)
  rw [he]
  exact hL.continuous_tangentMap (by simp)

omit [FiniteDimensional ℝ E] in
private lemma lifted_inChart (hL : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ L) (z s : TM)
    (ha : s.1 ∈ (chartAt E z.1).source) (hb : L s.1 ∈ (chartAt E (L z.1)).source) :
    extChartAt 𝓘(ℝ,E).tangent (lifted L z) (lifted L s) =
      tangentChange (mapCoords E L z.1 (L z.1)) (extChartAt 𝓘(ℝ,E).tangent z s) := by
  let v : E := s.2
  change (chartAt E (L z.1) (L s.1), tangentCoordChange 𝓘(ℝ,E) (L s.1) (L z.1) (L s.1)
      (chartDifferential E E L s.1 v)) =
    tangentChange (mapCoords E L z.1 (L z.1))
      (chartAt E z.1 s.1, tangentCoordChange 𝓘(ℝ,E) s.1 z.1 s.1 v)
  simp only [tangentChange, deriv_mapCoords hL ha hb, ContinuousLinearMap.comp_apply,
    chartTransition_leftInverse (mem_chart_source E s.1) ha _]
  simp only [mapCoords, (chartAt E z.1).left_inv ha]

private lemma lifted_integral (C : GeodesicallyComplete g) (h : NPC g)
    (hL : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ L)
    (hi : ∀ q : M, ∀ v w : E, g (L q) (chartDifferential E E L q v)
      (chartDifferential E E L q w) = g q v w) (z : TM) :
    IsMIntegralCurve (fun t => lifted L (C.flow t z)) (geodesicSpray g) := by
  intro t
  let γ := fun s => C.flow s z
  let y := γ t
  let e := extChartAt 𝓘(ℝ,E).tangent y
  let e' := extChartAt 𝓘(ℝ,E).tangent (lifted L y)
  let f := mapCoords E L y.1 (L y.1)
  have hr : Set.range 𝓘(ℝ,ℝ) = univ := Set.eq_univ_of_forall fun r => ⟨r,rfl⟩
  have hc : ContinuousAt γ t := (C.integral z).continuous.continuousAt
  have hc' : ContinuousAt (lifted L ∘ γ) t := (continuous_lifted hL).continuousAt.comp hc
  have hd : HasDerivAt (e ∘ γ) (show E × E from geodesicSpray g y) t := by
    have hd' := (C.integral z t).2
    rw [hr, hasFDerivWithinAt_univ] at hd'
    rw [hasDerivAt_iff_hasFDerivAt]
    exact hd'
  have hf : ContDiffAt ℝ ∞ f (e y).1 := smooth_mapCoords hL y.1
  have ht : DifferentiableAt ℝ (tangentChange f) (e y) := by
    have h₁ : ContDiffAt ℝ ∞ (fun q : E × E => q.1) (e y) := contDiff_fst.contDiffAt
    have h₂ : ContDiffAt ℝ ∞ (fun q : E × E => q.2) (e y) := contDiff_snd.contDiffAt
    exact ((hf.comp _ h₁).prodMk
      (((hf.fderiv_right (m := ∞) (by simp)).comp _ h₁).clm_apply h₂)).differentiableAt (by simp)
  have hs : fderiv ℝ (tangentChange f) (e y) (geodesicSpray g y) =
      (show E × E from geodesicSpray g (lifted L y)) := by
    change _ = sprayInChart (metricChristoffel (metricInChart g (L y.1))) (e' (lifted L y))
    unfold e'
    rw [lifted_inChart hL y y (mem_chart_source E _) (mem_chart_source E _)]
    exact spray_mapCoords h hL hi y.1 (e y).2
  have hm : HasDerivAt (e' ∘ (lifted L ∘ γ))
      (show E × E from geodesicSpray g (lifted L y)) t := by
    rw [← hs]
    have ha : HasDerivAt (tangentChange f ∘ (e ∘ γ))
        (fderiv ℝ (tangentChange f) (e y) (geodesicSpray g y)) t :=
      HasFDerivAt.comp_hasDerivAt t ht.hasFDerivAt hd
    apply ha.congr_of_eventuallyEq
    filter_upwards [hc.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ,E).tangent) y),
      hc'.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ,E).tangent)
        (lifted L y))] with s hx hx'
    exact lifted_inChart hL y (γ s) ((state_source _ _).mp hx) ((state_source _ _).mp hx')
  refine ⟨hc', ?_⟩
  rw [hr, hasFDerivWithinAt_univ]
  rw [hasDerivAt_iff_hasFDerivAt] at hm
  exact hm

/-- Naturality of the Riemannian exponential under a smooth local isometry.
The lifted isometry carries the geodesic with initial state `(q,v)` to the unique
geodesic with initial state `(L q, dL q v)`. -/
theorem exp_isometry [T2Space M] (C : GeodesicallyComplete g) (h : NPC g) {L : M → M}
    (hL : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ L)
    (hi : ∀ q : M, ∀ v w : E, g (L q) (chartDifferential E E L q v)
      (chartDifferential E E L q w) = g q v w) (q : M) (v : E) :
    C.exp (L q) (chartDifferential E E L q v) = L (C.exp q v) := by
  have : T2Space TM := tmHausdorff
  have hv := (contMDiff_geodesicSpray g h.symm h.pos h.smooth).of_le
    (show (1:ℕ∞ω) ≤ ∞ by simp)
  let z := init q v
  have ha := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    hv (C.integral (lifted L z)) (lifted_integral C h hL hi z) (by simp only [C.start])
  exact congrArg (fun u : TM => u.1) (congrFun ha 1)

end GeodesicallyComplete
end ComplexFiberBundle.Analysis.HarmonicMaps.Hadamard
end
