import NonlinearBKNMorphism.Geometry.KahlerFibrations.ChernMetricWithUnitaryLifts
import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedFrameGroups
import NonlinearBKNMorphism.Geometry.KahlerFibrations.FrameBundleTopology
import NonlinearBKNMorphism.Geometry.KahlerFibrations.KillingFieldTransport
import NonlinearBKNMorphism.Geometry.Mabuchi.CompactOrbitStabilizer
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.Mabuchi.Orbit
open ComplexFiberBundle.Geometry.Mabuchi
open OrbitLimits OrbitCharts FixedMetric

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}

open private preferred from NonlinearBKNMorphism.Geometry.KahlerFibrations.KillingFieldTransport
open private jointEvaluation continuousLimit analyticAtlas holomorphicLimit pullCoefficient
  from NonlinearBKNMorphism.Geometry.Mabuchi.CompactOrbitStabilizer

private lemma patchContinuousAt {V : Type*} [TopologicalSpace V] (g : Y → V) (y : Y)
    (h : ∀ c : Patch n Y, ∀ x ∈ c.dom, c.param x = y → ContinuousAt (g ∘ c.param) x) :
    ContinuousAt g y := by
  let e := chartAt (Coord n) y
  obtain ⟨c,he,hc⟩ := preferred (n := n) y
  have hy : y ∈ e.source := mem_chart_source _ _
  have hx : e y ∈ c.dom := he.symm ▸ e.map_source hy
  have hz : c.param (e y) = y := (hc _ hx).trans (e.left_inv hy)
  apply ((h c _ hx hz).comp (e.continuousAt hy)).congr
  filter_upwards [e.open_source.mem_nhds hy] with z hzs
  have hzc : e z ∈ c.dom := he.symm ▸ e.map_source hzs
  exact congrArg g ((hc _ hzc).trans (e.left_inv hzs))

private lemma weight_cont {w : ι → Y → ℝ} (hw : Metric L w)
    (i : ι) (y : Y) (hy : y ∈ L.U i) : ContinuousAt (w i) y := by
  apply patchContinuousAt (n := n)
  intro c x hx h
  exact (hw.1 i c x hx (h.symm ▸ hy)).continuousAt

private lemma change_cont (i j : ι) (y : Y) (hi : y ∈ L.U i) (hj : y ∈ L.U j) :
    ContinuousAt (L.τ i j) y := by
  apply patchContinuousAt (n := n)
  intro c x hx h
  exact (L.hol i j c x hx (h.symm ▸ hi) (h.symm ▸ hj)).continuousAt

variable {I : Type} {w : ι → Y → ℝ} {f : I → Bihol n Y} {d : Bihol n Y}
  {F : I → ι → ι → Y → ℂ} {l : Filter I}

private theorem bound_lift (hw : Metric L w) (hF : ∀ k, UnitaryLift L w (f k) (F k))
    (hb : ∀ y, Tendsto (fun p : I × Y => (f p.1).e p.2) (l ×ˢ 𝓝 y) (𝓝 (d.e y)))
    (i j : ι) (y : Y) (hi : y ∈ L.U i) (hj : d.e y ∈ L.U j) :
    ∃ R : ℝ, ∀ᶠ p in l ×ˢ 𝓝 y, p.2 ∈ L.U i ∧ (f p.1).e p.2 ∈ L.U j ∧
      ‖F p.1 i j p.2‖ ≤ R := by
  let a : ℝ → ℝ := fun x => Real.exp (-2 * Real.pi * x)
  have ha : Continuous a := by unfold a; fun_prop
  let b := a (w i y) / a (w j (d.e y))
  have ht : Tendsto (fun p : I × Y => a (w i p.2) / a (w j ((f p.1).e p.2)))
      (l ×ˢ 𝓝 y) (𝓝 b) :=
    ((ha.tendsto _).comp ((weight_cont hw i y hi).tendsto.comp tendsto_snd)).div
      ((ha.tendsto _).comp ((weight_cont hw j _ hj).tendsto.comp (hb y))) (Real.exp_ne_zero _)
  refine ⟨b + 2,?_⟩
  filter_upwards [tendsto_snd ((L.isOpen i).mem_nhds hi),hb y ((L.isOpen j).mem_nhds hj),
    ht.eventually (gt_mem_nhds (show b < b + 1 by linarith))] with p hp hq h
  refine ⟨hp,hq,?_⟩
  have hs : ‖F p.1 i j p.2‖ ^ 2 = a (w i p.2) / a (w j ((f p.1).e p.2)) := by
    apply (eq_div_iff (Real.exp_ne_zero _)).mpr
    rw [mul_comm]
    simpa [a, lengthSq] using (hF p.1).2.1 i j p.2 hp hq 1
  change a (w i p.2) / a (w j ((f p.1).e p.2)) < b + 1 at h
  rw [← hs] at h
  nlinarith [sq_nonneg (‖F p.1 i j p.2‖ - 1)]

private lemma limit_bounded (t : Ultrafilter I) {g : I → ℂ} {R : ℝ}
    (h : ∀ᶠ k in (t : Filter I), ‖g k‖ ≤ R) :
    ∃ z, Tendsto g (t : Filter I) (𝓝 z) := by
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0 : ℂ) R).ultrafilter_le_nhds (t.map g) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    filter_upwards [h] with x hx
    simpa using hx)
  exact ⟨z,hz⟩

open private cauchyBound from NonlinearBKNMorphism.Geometry.Mabuchi.OrbitHolomorphicLimits

/-- Local boundedness prevents loss of holomorphy when taking a pointwise limit
of the coordinate multipliers of a family of line bundle isomorphisms. -/
lemma boundedHolomorphicLimit [l.NeBot] {g : I → Coord n → ℂ} {h : Coord n → ℂ}
    {D : Set (Coord n)} {R : ℝ} (hD : IsOpen D)
    (hf : ∀ᶠ k in l, ∀ z ∈ D, ContDiffAt ℂ ∞ (g k) z ∧ ‖g k z‖ ≤ R)
    (ht : ∀ z ∈ D, Tendsto (fun k => g k z) l (𝓝 (h z))) :
    ∀ x ∈ D, ContDiffAt ℂ ∞ h x := by
  have joint (y : Coord n) (hy : y ∈ D) :
      Tendsto (fun p : I × Coord n => g p.1 p.2) (l ×ˢ 𝓝 y) (𝓝 (h y)) := by
    obtain ⟨r,hr,hrD⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hy)
    have hr' := half_pos hr
    have hrD' (w : Coord n) (hw : w ∈ Metric.ball y (r/2))
        (v : Coord n) (hv : v ∈ Metric.closedBall (0 : Coord n) (r/2)) : w + v ∈ D := by
      apply hrD
      have ht' := dist_triangle (w+v) w y
      rw [dist_self_add_left] at ht'
      rw [Metric.mem_closedBall,dist_zero_right] at hv
      rw [Metric.mem_ball] at hw ⊢
      linarith
    have hn : Tendsto (fun z : Coord n => R / (r/2) * ‖z-y‖) (𝓝 y) (𝓝 0) := by
      simpa using (show Continuous (fun z : Coord n => R / (r/2) * ‖z-y‖) by fun_prop).tendsto y
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hw : ∀ᶠ z in 𝓝 y, R / (r/2) * ‖z-y‖ < ε/2 := hn.eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [tendsto_snd.eventually hw,
      tendsto_snd.eventually (Metric.ball_mem_nhds y hr'),tendsto_fst.eventually hf,
      tendsto_fst.eventually (Metric.tendsto_nhds.mp (ht y hy) _ (half_pos hε))] with p he hp hgp hgy
    have hd (w : Coord n) (hw : w ∈ Metric.ball y (r/2)) :
        DifferentiableAt ℝ (g p.1) w ∧ ‖fderiv ℝ (g p.1) w‖ ≤ R / (r/2) := by
      have hm (v : Coord n) (hv : v ∈ Metric.closedBall (0 : Coord n) (r/2)) :=
        hgp _ (hrD' w hw v hv)
      have hwD : w ∈ D := hrD (Metric.ball_subset_ball (half_le_self hr.le) hw)
      refine ⟨((hgp w hwD).1.differentiableAt (by simp)).restrictScalars ℝ,?_⟩
      have hh := cauchyBound (g p.1) (fun _ => 0) w 0 hr'
        ((norm_nonneg _).trans (hgp y hy).2)
        (fun v hv => (hm v hv).1.differentiableAt (by simp))
        (fun _ _ => differentiableAt_const _) (fun v hv => by simpa using (hm v hv).2)
      simpa using hh
    have hs := (convex_ball y (r/2)).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (hd w hw).1) (fun w hw => (hd w hw).2) (Metric.mem_ball_self hr') hp
    have hu := dist_triangle (g p.1 p.2) (g p.1 y) (h y)
    rw [dist_eq_norm, dist_eq_norm] at hu
    change R / (r/2) * ‖p.2-y‖ < ε/2 at he
    change dist (g p.1 y) (h y) < ε/2 at hgy
    rw [dist_eq_norm]
    linarith
  have hd : DifferentiableOn ℂ h D := by
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    refine (jointLimit l g h x ?_ ?_).1
    · filter_upwards [hD.mem_nhds hx] with y hy using joint y hy
    · filter_upwards [tendsto_snd.eventually (hD.mem_nhds hx),tendsto_fst.eventually hf]
        with p hp hgp using (hgp _ hp).1.differentiableAt (by simp)
  intro x hx
  exact (NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_analyticOnNhd hD hd
    x hx).contDiffAt

/-- An ultrafilter limit of polarized maps again lifts to the same line bundle
when the given maps lift by isometries of a single Hermitian metric. -/
theorem holLift_limit (t : Ultrafilter I) (hw : Metric L w)
    (hF : ∀ k, UnitaryLift L w (f k) (F k))
    (hb : ∀ y, Tendsto (fun p : I × Y => (f p.1).e p.2)
      ((t : Filter I) ×ˢ 𝓝 y) (𝓝 (d.e y))) :
    ∃ H, HolLift L d H := by
  let l : Filter I := t
  have : l.NeBot := Ultrafilter.neBot _
  have exists_limit (i j : ι) (y : Y) :
      ∃ z, y ∈ L.U i → d.e y ∈ L.U j → Tendsto (fun k => F k i j y) l (𝓝 z) := by
    by_cases hv : y ∈ L.U i ∧ d.e y ∈ L.U j
    · obtain ⟨R,hR⟩ := bound_lift hw hF hb i j y hv.1 hv.2
      have ht : Tendsto (fun k : I => (k,y)) l (l ×ˢ 𝓝 y) :=
        tendsto_id.prodMk tendsto_const_nhds
      obtain ⟨z,hz⟩ := limit_bounded t (g := fun k => F k i j y) (R := R)
        ((ht.eventually hR).mono fun k hk => hk.2.2)
      exact ⟨z,fun _ _ => hz⟩
    exact ⟨0,fun hi hj => (hv ⟨hi,hj⟩).elim⟩
  choose H hH using exists_limit
  have hpt (y : Y) : Tendsto (fun k => (f k).e y) l (𝓝 (d.e y)) :=
    (hb y).comp (tendsto_id.prodMk tendsto_const_nhds)
  refine ⟨H,?_,?_,?_⟩
  · intro i j y hi hj
    have hf : Tendsto (fun k => lengthSq (w j ((f k).e y)) (F k i j y)) l
        (𝓝 (lengthSq (w j (d.e y)) (H i j y))) := by
      have hW : Tendsto (fun k => w j ((f k).e y)) l (𝓝 (w j (d.e y))) :=
        (weight_cont hw j (d.e y) hj).tendsto.comp (hpt y)
      unfold lengthSq
      have he : Tendsto (fun k => Real.exp (-2 * Real.pi * w j ((f k).e y))) l
          (𝓝 (Real.exp (-2 * Real.pi * w j (d.e y)))) :=
        (Real.continuous_exp.tendsto _).comp (hW.const_mul (-2 * Real.pi))
      exact he.mul ((hH i j y hi hj).norm.pow 2)
    have hc : Tendsto (fun k => lengthSq (w j ((f k).e y)) (F k i j y)) l
        (𝓝 (lengthSq (w i y) 1)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [(hpt y).eventually ((L.isOpen j).mem_nhds hj)] with k hk
      simpa using ((hF k).2.1 i j y hi hk 1).symm
    have eq := tendsto_nhds_unique hf hc
    intro hzero
    simp [lengthSq, hzero] at eq
    exact (Real.exp_ne_zero _) eq.symm
  · intro i j c x hx hi hj
    obtain ⟨R,hR⟩ := bound_lift hw hF hb i j _ hi hj
    have hp := (c.hol x hx).continuousAt.tendsto
    have ht : Tendsto (fun p : I × Coord n => (p.1,c.param p.2)) (l ×ˢ 𝓝 x)
        (l ×ˢ 𝓝 (c.param x)) := tendsto_fst.prodMk (hp.comp tendsto_snd)
    obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp (ht.eventually hR)
    have hxs : ∀ᶠ z in 𝓝 x, z ∈ B ∧ z ∈ c.dom ∧ c.param z ∈ L.U i ∧
        d.e (c.param z) ∈ L.U j :=
      (show ∀ᶠ z in 𝓝 x, z ∈ B from hB).and
        ((show ∀ᶠ z in 𝓝 x, z ∈ c.dom from c.openDom.mem_nhds hx).and
          ((hp.eventually ((L.isOpen i).mem_nhds hi)).and
          (((d.e.continuous.tendsto _).comp hp).eventually ((L.isOpen j).mem_nhds hj))))
    obtain ⟨D,hsub,ho,hxD⟩ := mem_nhds_iff.mp hxs
    refine boundedHolomorphicLimit (l := l) (g := fun k => F k i j ∘ c.param)
      (R := R) ho ?_ ?_ x hxD
    · filter_upwards [hA] with k hk z hz
      obtain ⟨hzB,hz',_⟩ := hsub hz
      have hv := hAB (show (k,z) ∈ A ×ˢ B from ⟨hk,hzB⟩)
      exact ⟨(hF k).1.2.1 i j c z hz' hv.1 hv.2.1,hv.2.2⟩
    · intro z hz
      exact hH i j _ (hsub hz).2.2.1 (hsub hz).2.2.2
  · intro i j i' j' y hi hj hi' hj'
    have ht := (hH i' j' y hi' hj').mul (tendsto_const_nhds (x := L.τ i i' y))
    have hu := ((change_cont j j' _ hj hj').tendsto.comp (hpt y)).mul (hH i j y hi hj)
    apply tendsto_nhds_unique (f := fun k => F k i' j' y * L.τ i i' y) ht
    apply hu.congr'
    filter_upwards [(hpt y).eventually ((L.isOpen j).mem_nhds hj),
      (hpt y).eventually ((L.isOpen j').mem_nhds hj')] with k hk hk'
    exact ((hF k).1.2.2 i j i' j' y hi hk hi' hk').symm

variable [CompactSpace Y] [T2Space Y]

/-- The stabilizer of a Kähler representative of the polarization is compact for the
compact-open topology of its actual action on the underlying manifold. -/
theorem compactPolarizedStabilizer (ho : Kahler om) (hL : InChernClass L om) :
    letI := actionTopology (evalGroup (unitaryGroup L om))
    CompactSpace (unitaryGroup L om) := by
  let := actionTopology (evalGroup (unitaryGroup L om))
  let : IsManifold 𝓘(ℂ,Coord n) ⊤ Y := analyticAtlas
  let K := unitaryGroup L om
  apply isCompact_univ_iff.mp
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro t _
  let l : Filter ↥K := t
  have : l.NeBot := Ultrafilter.neBot _
  let f : ↥K → Bihol n Y := Subtype.val
  let k : ↥K → Bihol n Y := fun i => reverseBihol (f i)
  let b (x : Y) := (t.map (fun i => (f i).e x)).lim
  let c (x : Y) := (t.map (fun i => (k i).e x)).lim
  have hb (x : Y) : Tendsto (fun i => (f i).e x) l (𝓝 (b x)) :=
    Ultrafilter.le_nhds_lim _
  have hc (x : Y) : Tendsto (fun i => (k i).e x) l (𝓝 (c x)) :=
    Ultrafilter.le_nhds_lim _
  have hback (i : ↥K) : pull (f i) om = om := i.property.1
  have hinv (i : ↥K) : pull (k i) om = om := (K.inv_mem i.property).1
  have hB := jointEvaluation ho f b hback hb
  have hC := jointEvaluation ho k c hinv hc
  have left (x : Y) : c (b x) = x := by
    have ht := (hC (b x)).comp (tendsto_id.prodMk (hb x))
    have hu : Tendsto (fun i : ↥K => (k i).e ((f i).e x)) l (𝓝 x) := by
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun i => ((f i).e.symm_apply_apply x).symm
    exact tendsto_nhds_unique ht hu
  have right (x : Y) : b (c x) = x := by
    have ht := (hB (c x)).comp (tendsto_id.prodMk (hc x))
    have hu : Tendsto (fun i : ↥K => (f i).e ((k i).e x)) l (𝓝 x) := by
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun i => ((f i).e.apply_symm_apply x).symm
    exact tendsto_nhds_unique ht hu
  let e : Y ≃ₜ Y :=
    { toEquiv := ⟨b,c,left,right⟩
      continuous_toFun := continuousLimit (fun i => (f i).e) b hB
      continuous_invFun := continuousLimit (fun i => (k i).e) c hC }
  let d : Bihol n Y := ⟨e,holomorphicLimit f b hB,holomorphicLimit k c hC⟩
  have hd : Tendsto (asMap ∘ f) l (𝓝 (asMap d)) := by
    apply ContinuousMap.tendsto_nhds_compactOpen.mpr
    intro U hU V hV hUV
    exact tube hU (fun i y => (f i).e y ∈ V)
      (fun y hy => hB y (hV.mem_nhds (hUV hy)))
  have hpres : pull d om = om := by
    let : TopologicalSpace (Bihol n Y) :=
      TopologicalSpace.induced (asMap (n := n) (Y := Y)) inferInstance
    have ha : Topology.IsInducing (asMap (n := n) (Y := Y)) := ⟨rfl⟩
    have hg : Tendsto f l (𝓝 d) := ha.tendsto_nhds_iff.mpr hd
    have hj : Continuous (fun p : Bihol n Y × Y => p.1.e p.2) :=
      (ha.continuous.comp continuous_fst).eval continuous_snd
    funext a z
    by_cases hz : z ∈ a.dom
    · have hh := (pullCoefficient id hj ho a d z hz).tendsto.comp hg
      have hh' : Tendsto (fun i => pull (f i) om a z) l (𝓝 (om a z)) := by
        apply tendsto_const_nhds.congr'
        exact Eventually.of_forall fun i => (congrFun (congrFun (hback i) a) z).symm
      exact tendsto_nhds_unique hh hh'
    · exact ((ho.1 (move d a)).2.1 z hz).trans ((ho.1 a).2.1 z hz).symm
  obtain ⟨w,hw,_,_,hunit⟩ := chernMetricWithUnitaryLifts ho hL
  have lifts (i : ↥K) : ∃ F, UnitaryLift L w (f i) F := by
    obtain ⟨F,hF,_⟩ := hunit (f i) i.property
    exact ⟨F,hF⟩
  choose F hF using lifts
  have hdK : d ∈ K := ⟨hpres,holLift_limit (d := d) t hw hF hB⟩
  refine ⟨⟨d,hdK⟩,Set.mem_univ _,?_⟩
  change Tendsto id l (𝓝 (⟨d,hdK⟩ : K))
  exact (action_inducing (evalGroup K)).tendsto_nhds_iff.mpr hd

/-- The same stabilizer, as a subset of the full polarized group. -/
theorem compactStabilizerImage (ho : Kahler om) (hL : InChernClass L om) :
    letI := actionTopology (evalGroup (polarizedGroup L))
    IsCompact (Set.range (Subgroup.inclusion (unitary_le L om))) := by
  let := actionTopology (evalGroup (polarizedGroup L))
  let := actionTopology (evalGroup (unitaryGroup L om))
  let := compactPolarizedStabilizer ho hL
  apply isCompact_range
  exact (action_inducing (evalGroup (polarizedGroup L))).continuous_iff.mpr
    (action_inducing (evalGroup (unitaryGroup L om))).continuous


omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] in
theorem actionHausdorff (G : Subgroup (Bihol n Y)) :
    letI := actionTopology (evalGroup G)
    T2Space G := by
  let := actionTopology (evalGroup G)
  have hi : Topology.IsEmbedding (actionMap (evalGroup G)) := by
    refine ⟨action_inducing _,?_⟩
    intro g h he
    exact Subtype.ext (bihol_ext fun y => congrArg (fun f : C(Y,Y) => f y) he)
  exact hi.t2Space

theorem closedStabilizerImage (ho : Kahler om) (hL : InChernClass L om) :
    letI := actionTopology (evalGroup (polarizedGroup L))
    IsClosed (Set.range (Subgroup.inclusion (unitary_le L om))) := by
  let := actionTopology (evalGroup (polarizedGroup L))
  let := actionHausdorff (polarizedGroup L)
  exact (compactStabilizerImage ho hL).isClosed

/-- The topology is forced in any σ-compact topological group presentation
of the stabilizer acting continuously and faithfully on the fiber. -/
theorem stabilizerPresentation {J : Type*} [Group J] [TopologicalSpace J]
    [IsTopologicalGroup J] [SigmaCompactSpace J] (ho : Kahler om) (hL : InChernClass L om)
    (a : J → Bihol n Y) (h1 : ∀ y, (a 1).e y = y)
    (hm : ∀ j k y, (a (j*k)).e y = (a j).e ((a k).e y))
    (hc : Continuous (fun p : J × Y => (a p.1).e p.2))
    (hi : Function.Injective (fun j => fun y => (a j).e y))
    (hs : ∀ f : Bihol n Y, Stabilizes L om f ↔ ∃ j, ∀ y, (a j).e y = f.e y) :
    letI := actionTopology (evalGroup (unitaryGroup L om))
    CompactSpace J ∧ ∃ e : J ≃ₜ (unitaryGroup L om),
      (∀ j, (e j).val = a j) ∧ ∀ j k, e (j*k) = e j * e k := by
  let K := unitaryGroup L om
  let := actionTopology (evalGroup K)
  let := action_topologicalGroup (evalGroup K)
  let := actionHausdorff K
  let := compactPolarizedStabilizer ho hL
  let φ : J →* K :=
    { toFun j := ⟨a j, (hs _).mpr ⟨j, fun _ => rfl⟩⟩
      map_one' := Subtype.ext (bihol_ext h1)
      map_mul' j k := Subtype.ext (bihol_ext (hm j k)) }
  have he : Function.Bijective φ := by
    constructor
    · intro j k h
      apply hi
      funext y
      exact congrArg (fun b : K => b.val.e y) h
    · intro g
      obtain ⟨j,hj⟩ := (hs _).mp g.property
      exact ⟨j,Subtype.ext (bihol_ext hj)⟩
  have hφ : Continuous φ :=
    (action_inducing (evalGroup K)).continuous_iff.mpr
      (ContinuousMap.continuous_of_continuous_uncurry (actionMap (evalGroup K) ∘ φ) hc)
  let e := (Equiv.ofBijective φ he).toHomeomorphOfContinuousOpen hφ
    (φ.isOpenMap_of_sigmaCompact he.2 hφ)
  exact ⟨e.symm.compactSpace,e,fun _ => rfl,map_mul φ⟩

open ComplexFiberBundle.Algebra.LieGroups.RealCenter
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields

/-- Compactness for the stabilizer action used in the connection construction. -/
theorem compactAction_compact {J K : Type} [Group J] [TopologicalSpace J]
    [IsTopologicalGroup J] [SigmaCompactSpace J] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {C : Frame J K} {ρ : K →ₗ[ℝ] holFields (Coord n) Y}
    (A : Matsushima.CompactAction L om C ρ) (ho : Kahler om) (hL : InChernClass L om) :
    CompactSpace J :=
  (stabilizerPresentation ho hL A.act A.one A.mul A.cont A.faithful A.image).1


end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
