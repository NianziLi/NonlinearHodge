import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatExponentialFrames
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatRestartCoordinates
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatDirectionBound
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatMetricCoercive
import NonlinearBKNMorphism.Analysis.HarmonicMaps.InvariantMetricCoordinates

noncomputable section
open Set Filter Metric
open scoped ContDiff Manifold Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
open CompactRealFormMetricDescent Hadamard Hadamard.GeodesicallyComplete Parabolic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

section Estimates
variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [T2Space Y] {m : Y → Bil F}

private theorem logMetric [SimplyConnectedSpace Y] (C : GeodesicallyComplete m) (hn : NPC m)
    (y q r : Y) (hy : q ∈ (chartAt F y).source) :
    let v := logInFrame C hn y q r
    metricInChart m y (chartAt F y q) v v = distance m r q ^ 2 := by
  have hD := C.D_eq_log hn q r
  change distance m r q ^ 2 / 2 = _ at hD
  dsimp only [logInFrame]
  rw [metricInChart_apply m hy, frame_cancel (mem_chart_source F q) hy]
  linarith

private def inverseChartLog [SimplyConnectedSpace Y]
    (C : GeodesicallyComplete m) (hn : NPC m)
    (a : E → Y) (y j : Y) (z : E × F) : F :=
  logInFrame C hn y (a z.1) ((chartAt F j).symm z.2)

private theorem inverseChartLog_smooth [SimplyConnectedSpace Y]
    (C : GeodesicallyComplete m) (hn : NPC m)
    {a : E → Y} {x : E} (ha : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ a x)
    {y j q : Y} (hy : a x ∈ (chartAt F y).source) (hj : q ∈ (chartAt F j).source) :
    ContDiffAt ℝ ∞ (inverseChartLog C hn a y j) (x,chartAt F j q) := by
  have hf : ContMDiffAt 𝓘(ℝ,E × F) 𝓘(ℝ,E) ∞ Prod.fst (x,chartAt F j q) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have hs : ContMDiffAt 𝓘(ℝ,E × F) 𝓘(ℝ,F) ∞ Prod.snd (x,chartAt F j q) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  have hc : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F j).symm (chartAt F j q) :=
    contMDiffOn_chart_symm.contMDiffAt
      ((chartAt F j).open_target.mem_nhds ((chartAt F j).map_source hj))
  exact logInFrame_smooth C hn (ha.comp _ hf) (hc.comp (x,chartAt F j q) hs) hy

private theorem compact_local_constants {A : Type*} [TopologicalSpace A] {K : Set A}
    (hK : IsCompact K) (P : A → ℝ → Prop)
    (h : ∀ x ∈ K, ∃ S ∈ 𝓝[K] x, ∃ B : ℝ, ∀ z ∈ S, P z B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, ∃ B ≤ M, P z B := by
  refine hK.induction_on (p := fun S => ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ S, ∃ B ≤ M, P z B)
    ⟨0,le_rfl,fun _ hz => False.elim hz⟩ ?_ ?_ ?_
  · rintro S T hst ⟨M,hM,hm⟩
    exact ⟨M,hM,fun z hz => hm z (hst hz)⟩
  · rintro S T ⟨M,hM,hm⟩ ⟨N,_,hn⟩
    refine ⟨max M N,hM.trans (le_max_left _ _),fun z hz => ?_⟩
    rcases hz with hz|hz
    · obtain ⟨b,hb,h⟩ := hm z hz
      exact ⟨b,hb.trans (le_max_left _ _),h⟩
    obtain ⟨b,hb,h⟩ := hn z hz
    exact ⟨b,hb.trans (le_max_right _ _),h⟩
  intro x hx
  obtain ⟨S,hs,B,hB⟩ := h x hx
  exact ⟨S,hs,max B 0,le_max_right _ _,fun z hz => ⟨B,le_max_left _ _,hB z hz⟩⟩

private theorem sourceMetricUpper {g : X → Bil E} (hg : IsSmoothRiemannianMetric E g)
    (p : X) {K : Set E} (hK : IsCompact K) (hi : K ⊆ (chartAt E p).target)
    [FiniteDimensional ℝ E] :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ K, ∀ v : E, ‖v‖ ≤ 1 → metricInChart g p x v v ≤ A := by
  have hc : ContinuousOn (metricInChart g p) K := by
    intro x hx
    have ht := hi hx
    have hh := metricInChart_smooth hg p _ ((chartAt E p).map_target ht)
    rw [(chartAt E p).right_inv ht] at hh
    exact hh.continuousAt.continuousWithinAt
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max A 0,le_max_right _ _,fun x hx v hv => ?_⟩
  let B := metricInChart g p x
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
    (((B v).le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans
      ((B.le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans
        ((hA x hx).trans (le_max_left _ _)))))))

section LogChart

variable [SimplyConnectedSpace Y] (C : GeodesicallyComplete m) (hn : NPC m)

omit [NormedSpace ℝ E] in
private theorem logRadius (hm : IsSmoothRiemannianMetric F m)
    {a : E → Y} {y : Y} {K : Set E} (hK : IsCompact K) (ha : ContinuousOn a K)
    (hy : ∀ x ∈ K, a x ∈ (chartAt F y).source) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ q, distance m q (a x) ≤ R →
      ‖logInFrame C hn y (a x) q‖ ≤ B := by
  obtain ⟨c,hc,h⟩ := metricInChart_coercive hm hK ha y hy
  refine ⟨Real.sqrt (c * R^2),Real.sqrt_nonneg _,fun x hx q hq => ?_⟩
  have h₀ : 0 ≤ distance m q (a x) := ENNReal.toReal_nonneg
  apply Real.le_sqrt_of_sq_le
  exact (h x hx _).trans (mul_le_mul_of_nonneg_left
    ((logMetric C hn y (a x) q (hy x hx)).le.trans (pow_le_pow_left₀ h₀ hq 2)) hc)

private theorem compactLogCharts (hm : IsSmoothRiemannianMetric F m)
    {K : Set (E × F)} (hK : IsCompact K) {a : E → Y} {φ : E × F → Y}
    (hφ : ContinuousOn φ K) (y : Y)
    (ha : ∀ z ∈ K, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ a z.1)
    (hy : ∀ z ∈ K, a z.1 ∈ (chartAt F y).source) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, ∃ (j : Y) (c : ℝ),
      φ z ∈ (chartAt F j).source ∧ 0 ≤ c ∧ c ≤ M ∧
      (∀ v : F, ‖v‖^2 ≤ c * metricInChart m j (chartAt F j (φ z)) v v) ∧
      ‖fderiv ℝ (inverseChartLog C hn a y j) (z.1,chartAt F j (φ z))‖ ≤ M := by
  let P := fun (z : E × F) (B : ℝ) => ∃ (j : Y) (c : ℝ),
      φ z ∈ (chartAt F j).source ∧ 0 ≤ c ∧ c ≤ B ∧
      (∀ v : F, ‖v‖^2 ≤ c * metricInChart m j (chartAt F j (φ z)) v v) ∧
      ‖fderiv ℝ (inverseChartLog C hn a y j) (z.1,chartAt F j (φ z))‖ ≤ B
  suffices H : ∀ z ∈ K, ∃ S ∈ 𝓝[K] z, ∃ B : ℝ, ∀ w ∈ S, P w B by
    obtain ⟨M,hM,h⟩ := compact_local_constants hK P H
    refine ⟨M,hM,fun z hz => ?_⟩
    obtain ⟨B,hB,j,c,hj,hc,hc',hv,hD⟩ := h z hz
    exact ⟨j,c,hj,hc,hc'.trans hB,hv,hD.trans hB⟩
  intro z hz
  let j := φ z
  let b := chartAt F j
  have hmem : φ z ∈ b.source := mem_chart_source F j
  have hs : φ ⁻¹' b.source ∈ 𝓝[K] z := hφ z hz (b.open_source.mem_nhds hmem)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhdsWithin_iff.mp hs
  let S := K ∩ closedBall z (r/2)
  have hS : IsCompact S := hK.inter_right isClosed_closedBall
  have hsK : S ⊆ K := inter_subset_left
  have ht (w) (hw : w ∈ S) : φ w ∈ b.source :=
    hr' ⟨closedBall_subset_ball (by linarith : r/2 < r) hw.2,hw.1⟩
  obtain ⟨c,hc,hc'⟩ := metricInChart_coercive hm hS (hφ.mono hsK) j ht
  let L := inverseChartLog C hn a y j
  let A := fun w : E × F => (w.1,b (φ w))
  have hcA : ContinuousOn A S :=
    continuous_fst.continuousOn.prodMk (b.continuousOn.comp (hφ.mono hsK) ht)
  have hDL : ContinuousOn ((fderiv ℝ L) ∘ A) S := by
    intro w hw
    have h := inverseChartLog_smooth C hn (ha w hw.1) (hy w hw.1) (ht w hw)
    have hD : ContinuousAt (fderiv ℝ L) (A w) := h.continuousAt_fderiv (by simp)
    exact hD.comp_continuousWithinAt (hcA w hw)
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn hDL
  refine ⟨S,inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ (by linarith : 0 < r/2))),
    max B c,fun w hw => ?_⟩
  exact ⟨j,c, ht w hw,hc,le_max_right _ _,hc' w hw,(hB w hw).trans (le_max_left _ _)⟩

end LogChart

omit [FiniteDimensional ℝ F] in
private theorem derivChainBound {U V : E × ℝ → F} {L : E × F → F}
    {x : E} {t : ℝ} {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hu : DifferentiableAt ℝ U (x,t))
    (hl : DifferentiableAt ℝ L (x,U (x,t)))
    (he : V =ᶠ[𝓝 (x,t)] fun z => L (z.1,U z))
    (hL : ‖fderiv ℝ L (x,U (x,t))‖ ≤ M)
    (hx : ∀ v : E, ‖v‖ ≤ 1 → ‖fderiv ℝ U (x,t) (v,0)‖ ≤ B)
    (ht : ‖fderiv ℝ U (x,t) (0,1)‖ ≤ B) :
    ‖fderiv ℝ (fun y => V (y,t)) x‖ ≤ M * max 1 B ∧
    ‖deriv (fun s => V (x,s)) t‖ ≤ M * max 1 B := by
  let J := fun z : E × ℝ => (z.1,U z)
  let A := (ContinuousLinearMap.fst ℝ E ℝ).prod (fderiv ℝ U (x,t))
  have hJ : HasFDerivAt J A (x,t) :=
    (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.prodMk hu.hasFDerivAt
  let W := (fderiv ℝ L (x,U (x,t))).comp A
  have hV : HasFDerivAt V W (x,t) :=
    (hl.hasFDerivAt.comp (x,t) hJ).congr_of_eventuallyEq he
  have hA (v : E) (s : ℝ) (hv : ‖v‖ ≤ 1) (h : ‖fderiv ℝ U (x,t) (v,s)‖ ≤ B) :
      ‖W (v,s)‖ ≤ M * max 1 B := by
    refine ((fderiv ℝ L (x,U (x,t))).le_opNorm (A (v,s))).trans
      (mul_le_mul hL ?_ (norm_nonneg _) hM)
    change ‖(v,fderiv ℝ U (x,t) (v,s))‖ ≤ _
    rw [Prod.norm_def]
    exact max_le_max hv h
  constructor
  · have hs : HasFDerivAt (fun y => (y,t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
    change ‖fderiv ℝ (V ∘ fun y => (y,t)) x‖ ≤ _
    rw [(hV.comp x hs).fderiv]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg hM (le_max_of_le_right hB))
    intro v hv
    exact hA v 0 hv.le (hx v hv.le)
  have hs : HasDerivAt (fun s => (x,s)) ((0:E),(1:ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  change ‖deriv (V ∘ fun s => (x,s)) t‖ ≤ _
  rw [(hV.comp_hasDerivAt t hs).deriv]
  exact hA 0 1 (by simp) ht

private theorem logJetBound [SimplyConnectedSpace Y] (C : GeodesicallyComplete m) (hn : NPC m)
    {a : E → Y} {x : E} {t : ℝ} {y j : Y} {u : E × ℝ → Y}
    (ha : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ a x)
    (hu : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,F) ∞ u (x,t))
    (hy : a x ∈ (chartAt F y).source) (hj : u (x,t) ∈ (chartAt F j).source)
    {M A R c : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hc : 0 ≤ c) (hcM : c ≤ M)
    (hc' : ∀ v : F, ‖v‖^2 ≤ c * metricInChart m j (chartAt F j (u (x,t))) v v)
    (hL : ‖fderiv ℝ (inverseChartLog C hn a y j) (x,chartAt F j (u (x,t)))‖ ≤ M)
    (hsp : let U := chartAt F j ∘ u
           ∀ v : E, ‖v‖ ≤ 1 → metricInChart m j (U (x,t))
             (fderiv ℝ U (x,t) (v,0)) (fderiv ℝ U (x,t) (v,0)) ≤ A * R)
    (htm : let U := chartAt F j ∘ u
           metricInChart m j (U (x,t)) (fderiv ℝ U (x,t) (0,1))
             (fderiv ℝ U (x,t) (0,1)) ≤ R) :
    let V := fun z : E × ℝ => logInFrame C hn y (a z.1) (u z)
    let B := M * max 1 (Real.sqrt (M * (max 1 A * R)))
    ‖fderiv ℝ (fun z => V (z,t)) x‖ ≤ B ∧ ‖deriv (fun s => V (x,s)) t‖ ≤ B := by
  let U := chartAt F j ∘ u
  have hd : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F j) (u (x,t)) :=
    contMDiffOn_chart.contMDiffAt ((chartAt F j).open_source.mem_nhds hj)
  have hu' : DifferentiableAt ℝ U (x,t) :=
    (contMDiffAt_iff_contDiffAt.mp (hd.comp (x,t) hu)).differentiableAt (by simp)
  have hh (v : F) (h : metricInChart m j (U (x,t)) v v ≤ max 1 A * R) :
      ‖v‖ ≤ Real.sqrt (M * (max 1 A * R)) := by
    refine Real.le_sqrt_of_sq_le ((hc' v).trans ?_)
    exact (mul_le_mul_of_nonneg_left h hc).trans
      (mul_le_mul_of_nonneg_right hcM (mul_nonneg (le_max_of_le_right hA) hR))
  let L := inverseChartLog C hn a y j
  let V := fun z : E × ℝ => logInFrame C hn y (a z.1) (u z)
  let B := Real.sqrt (M * (max 1 A * R))
  have hl : DifferentiableAt ℝ L (x,U (x,t)) :=
    (inverseChartLog_smooth C hn ha hy hj).differentiableAt (by simp)
  refine derivChainBound (U := U) (V := V) (L := L) (B := B) (M := M)
    (x := x) (t := t) (Real.sqrt_nonneg _) hM hu' hl ?_ hL ?_ ?_
  · filter_upwards [hu.continuousAt ((chartAt F j).open_source.mem_nhds hj)] with z hz
    simp only [V,L,inverseChartLog,U,Function.comp_apply,(chartAt F j).left_inv hz]
  · exact fun v hv => hh _ ((hsp v hv).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hR))
  exact hh _ (htm.trans (le_mul_of_one_le_left hR (le_max_left _ _)))

end Estimates

namespace HeatCover

variable {S D Y : Type*} [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace Y]
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E S] [ChartedSpace E D]
    [IsManifold 𝓘(ℝ,E) ∞ D] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [FiniteDimensional ℝ F] [T2Space Y] [SimplyConnectedSpace Y]
    {Γ : Type*} [Group Γ] [MulAction Γ D]
    {π : D → S} {f : D → Y} {m : Y → Bil F} {L : Γ → Y → Y}

private def jetEstimate (v : E × ℝ → F) (x : E) (t M : ℝ) : Prop :=
  ‖v (x,t)‖ ≤ M ∧ ‖fderiv ℝ (fun y => v (y,t)) x‖ ≤ M ∧
      ‖deriv (fun s => v (x,s)) t‖ ≤ M

private theorem patchBound (P : HeatCover E F π f) (C : GeodesicallyComplete m) (hn : NPC m)
    (H : HeatDeck (E:=E) π f m L) {g : D → Bil E}
    (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m)
    (R : ℝ) (i : Fin P.count) :
    ∃ M : ℝ, ∀ (I : Set ℝ) (u : D × ℝ → Y) (e q : S × ℝ → ℝ), IsOpen I →
      MetricHeatFlowOn g m u (fun z => e (π z.1,z.2)) (fun z => q (π z.1,z.2)) I →
      ∀ t ∈ I, (∀ y, e (y,t) ≤ R ∧ q (y,t) ≤ R) →
      (∀ d, distance m (u (d,t)) (f d) ≤ R) →
      ∀ x ∈ closedBall (P.patch i).center (3*(P.patch i).r),
        jetEstimate (P.restartCoordinates C hn u i) x t M := by
  let p := P.patch i
  let K := closedBall p.center (3*p.r)
  have hK : IsCompact K := isCompact_closedBall _ _
  have h4 : K ⊆ closedBall p.center (4*p.r) :=
    closedBall_subset_closedBall (by linarith [p.hr] : 3*p.r ≤ 4*p.r)
  have hi := h4.trans p.inside
  let a := f ∘ p.lift
  have ha (x) (hx : x ∈ K) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ a x := by
    have h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ p.lift x :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt E p.p).open_target.mem_nhds (hi hx))
    exact (H.smooth _).comp x h
  have hy (x) (hx : x ∈ K) : a x ∈ (chartAt F p.y).source := p.target x (h4 hx)
  obtain ⟨B,_,hb⟩ := logRadius C hn hm hK
    (show ContinuousOn a K from fun x hx => (ha x hx).continuousAt.continuousWithinAt) hy R
  let φ : E × F → Y := heatCoordinates (E := E) C f p.p p.y
  have hφ : ContinuousOn φ (K ×ˢ closedBall (0:F) B) := by
    intro z hz
    exact (heatCoordinates_regular (E := E) C hn f H.smooth p.p p.y (hi hz.1)
      (hy z.1 hz.1) z.2).1.continuousAt.continuousWithinAt
  obtain ⟨M,hM,hchart⟩ := compactLogCharts C hn hm (hK.prod (isCompact_closedBall _ B)) hφ
    p.y (a := a) (fun z hz => ha z.1 hz.1) (fun z hz => hy z.1 hz.1)
  obtain ⟨A,hA,hg'⟩ := sourceMetricUpper hg p.p hK hi
  let R' := max R 0
  have hR : 0 ≤ R' := le_max_right _ _
  let B' := M * max 1 (Real.sqrt (M * (max 1 A * R')))
  refine ⟨max B B',?_⟩
  intro I u e q ho h t ht hq hd x hx
  let V := P.restartCoordinates C hn u i
  let U := fun z : E × ℝ => u (p.lift z.1,z.2)
  have hV : ‖V (x,t)‖ ≤ B := hb x hx _ (hd (p.lift x))
  have hz : (x,V (x,t)) ∈ K ×ˢ closedBall (0:F) B :=
    ⟨hx,by simpa [mem_closedBall] using hV⟩
  have hexp : φ (x,V (x,t)) = U (x,t) := expInFrame_logInFrame C hn (hy x hx) _
  have hch := hchart (x,V (x,t)) hz
  rw [hexp] at hch
  obtain ⟨j,c,hj,hc,hcM,hc',hL⟩ := hch
  have hu : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,F) ∞ U (x,t) := by
    have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ p.lift x :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt E p.p).open_target.mem_nhds (hi hx))
    have h₁ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,E) ∞ Prod.fst (x,t) :=
      contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
    have h₂ : ContMDiffAt 𝓘(ℝ,E × ℝ) 𝓘(ℝ,ℝ) ∞ Prod.snd (x,t) :=
      contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
    exact (h.smooth.contMDiffAt ((isOpen_univ.prod ho).mem_nhds ⟨mem_univ _,ht⟩)).comp (x,t)
      ((hs.comp (x,t) h₁).prodMk h₂)
  have hr := hq (π (p.lift x))
  have hh := h.direction_bound hg hm p.p j (R := R') (x := x) (t := t) (hi hx) ht hj
    (hr.1.trans (show R ≤ R' from le_max_left _ _)) (hr.2.trans (le_max_left _ _))
  obtain ⟨hs,htm⟩ := logJetBound C hn (u := U) (a := a) (x := x) (t := t)
    (y := p.y) (j := j) (M := M) (A := A) (R := R') (c := c) (ha x hx) hu (hy x hx) hj hM hA hR hc hcM hc' hL
    (fun v hv => (hh.1 v).trans (mul_le_mul_of_nonneg_right (hg' x hx v hv) hR)) hh.2
  exact ⟨hV.trans (le_max_left _ _),hs.trans (le_max_right _ _),htm.trans (le_max_right _ _)⟩

/-- Uniform control of the restart coordinates on a finite collection of closed
patches. The constant depends only on the reference data and the scalar bound. -/
theorem restartCoordinates_bound (P : HeatCover E F π f) (C : GeodesicallyComplete m)
    (hn : NPC m) (H : HeatDeck (E:=E) π f m L) {g : D → Bil E}
    (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (I : Set ℝ) (u : D × ℝ → Y) (e q : S × ℝ → ℝ), IsOpen I →
      MetricHeatFlowOn g m u (fun z => e (π z.1,z.2)) (fun z => q (π z.1,z.2)) I →
      ∀ t ∈ I, (∀ y, e (y,t) ≤ R ∧ q (y,t) ≤ R) →
      (∀ d, distance m (u (d,t)) (f d) ≤ R) →
      ∀ i, ∀ x ∈ closedBall (P.patch i).center (3*(P.patch i).r),
        let v := P.restartCoordinates C hn u i
        ‖v (x,t)‖ ≤ M ∧ ‖fderiv ℝ (fun y => v (y,t)) x‖ ≤ M ∧
          ‖deriv (fun s => v (x,s)) t‖ ≤ M := by
  choose B hB using patchBound P C hn H hg hm R
  obtain ⟨M,hM⟩ := (Set.finite_range B).bddAbove
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro I u e q ho h t ht hq hd i x hx
  have hle : B i ≤ max M 0 := (hM (mem_range_self i)).trans (le_max_left _ _)
  obtain ⟨h₁,h₂,h₃⟩ := hB i I u e q ho h t ht hq hd x hx
  exact ⟨h₁.trans hle,h₂.trans hle,h₃.trans hle⟩

end HeatCover

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
