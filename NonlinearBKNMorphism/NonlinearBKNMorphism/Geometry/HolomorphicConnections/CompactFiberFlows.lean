import NonlinearBKNMorphism.Geometry.HolomorphicConnections.JointHolomorphicCriterion
import NonlinearBKNMorphism.Analysis.ODE.ComplexFlowComposition
import NonlinearBKNMorphism.Analysis.ODE.ComplexODEUniqueness
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
open Filter Set Metric
open scoped Classical Topology Manifold ContDiff NNReal
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open NonlinearHodge.PaperGeometry ComplexODE MultiComplexRegularity

namespace ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

/- Proposition 2.24. Glue local complex flows of a holomorphic field on
a compact fiber. Time is uniform on the fiber only after gluing germs.
The vector fields used later need not commute with one another. -/

lemma uniqueness {P : Type*} [TopologicalSpace P] {b : P} {Z : E → E}
    {F G : ℂ × P → E} (cz : ContDiffAt ℂ 1 Z (F (0,b)))
    (cf : ContinuousAt F (0,b)) (cg : ContinuousAt G (0,b))
    (hz : ∀ᶠ y in 𝓝 b, F (0,y) = G (0,y))
    (df : ∀ᶠ p in 𝓝 ((0 : ℂ),b), HasDerivAt (fun t => F (t,p.2)) (Z (F p)) p.1)
    (dg : ∀ᶠ p in 𝓝 ((0 : ℂ),b), HasDerivAt (fun t => G (t,p.2)) (Z (G p)) p.1) :
    F =ᶠ[𝓝 (0,b)] G := by
  obtain ⟨K,S,hS,lip⟩ := cz.exists_lipschitzOnWith
  have hG : S ∈ 𝓝 (G (0,b)) := hz.self_of_nhds ▸ hS
  have h := ((df.and dg).and (cf.tendsto.eventually (eventually_mem_set.mpr hS))).and
    (cg.tendsto.eventually (eventually_mem_set.mpr hG))
  rw [nhds_prod_eq] at h
  obtain ⟨r,hr,B,hb,hb'⟩ := Metric.eventually_nhds_prod_iff.mp h
  rw [EventuallyEq,nhds_prod_eq]
  apply Filter.eventually_prod_iff.mpr
  refine ⟨fun t => t ∈ ball (0 : ℂ) r, ball_mem_nhds _ hr, _, hb.and hz, ?_⟩
  intro t ht y hy
  have sol := fun u (hu : u ∈ ball (0 : ℂ) r) => hb' (mem_ball.mp hu) hy.1
  exact unique_on_disk (V := fun _ => Z) (f := fun u => F (u,y)) (g := fun u => G (u,y))
    (fun _ _ => lip) (fun u hu => (sol u hu).1.1.1) (fun u hu => (sol u hu).1.1.2)
    (fun u hu => (sol u hu).1.2) (fun u hu => (sol u hu).2) hy.2 ht

def coefficient (Z : holFields E Y) (a : Y) (z : E) := atFrame E a z Z.val

structure Local (Z : holFields E Y) (a : Y) where
  U : Set E
  openU : IsOpen U
  center : origin E a ∈ U
  inside : U ⊆ (chartAt E a).target
  flow : AutonomousFlow (coefficient Z a) U (chartAt E a).target

variable {Z : holFields E Y} {a : Y}

lemma local_exists [FiniteDimensional ℂ E] (A : ComplexAtlas E Y) (Z : holFields E Y) (a : Y) :
    Nonempty (Local Z a) := by
  have h : DifferentiableOn ℂ (coefficient Z a) (chartAt E a).target :=
    fun _ hz => ((allCharts A Z hz).differentiableAt (by simp)).differentiableWithinAt
  obtain ⟨r,hr,⟨p⟩⟩ := exists_autonomousFlow_near (chartAt E a).open_target h
    ((chartAt E a).map_source (mem_chart_source E a))
  have sub : ball (origin E a) (r/4) ⊆ (chartAt E a).target := by
    intro w hw
    exact p.initial w hw ▸ p.inside 0 w (mem_ball_self p.radius_pos) hw
  exact ⟨⟨_, isOpen_ball, mem_ball_self (by linarith : 0 < r/4), sub,p⟩⟩

namespace Local

variable (L : Local Z a)

def domain := (chartAt E a).source ∩ (chartAt E a) ⁻¹' L.U

lemma open_domain : IsOpen L.domain := (chartAt E a).isOpen_inter_preimage L.openU

lemma center_mem : a ∈ L.domain := ⟨mem_chart_source E a,L.center⟩

def value (p : ℂ × Y) := (chartAt E a).symm (L.flow.value (p.1,chartAt E a p.2))

lemma initial {x : Y} (hx : x ∈ L.domain) : L.value (0,x) = x := by
  unfold value
  rw [L.flow.initial _ hx.2,(chartAt E a).left_inv hx.1]

lemma continuous {x : Y} (hx : x ∈ L.domain) : ContinuousAt L.value (0,x) := by
  have hd := L.flow.holomorphic.differentiableAt
    ((isOpen_ball.prod L.openU).mem_nhds (show ((0 : ℂ),chartAt E a x) ∈
      ball 0 L.flow.radius ×ˢ L.U from ⟨mem_ball_self L.flow.radius_pos,hx.2⟩))
  have hs := (chartAt E a).symm.continuousAt
    (L.flow.inside 0 (chartAt E a x) (mem_ball_self L.flow.radius_pos) hx.2)
  have hq : ContinuousAt (fun p : ℂ × Y => (p.1,chartAt E a p.2)) (0,x) :=
    continuousAt_fst.prodMk (((chartAt E a).continuousAt hx.1).comp (x := ((0 : ℂ),x)) continuousAt_snd)
  exact hs.comp (f := fun p : ℂ × Y => L.flow.value (p.1,chartAt E a p.2)) (hd.continuousAt.comp (f := fun p : ℂ × Y => (p.1,chartAt E a p.2)) hq)

lemma equation (A : ComplexAtlas E Y) {x : Y} (hx : x ∈ L.domain) :
    ∀ᶠ p in 𝓝 ((0 : ℂ),x), HasDerivAt (fun t => chartAt E x (L.value (t,p.2)))
      (coefficient Z x (chartAt E x (L.value p))) p.1 := by
  have lim : Tendsto L.value (𝓝 (0,x)) (𝓝 x) := by
    simpa only [L.initial hx] using (L.continuous hx).tendsto
  filter_upwards [lim.eventually ((chartAt E x).open_source.eventually_mem (mem_chart_source E x)),
    continuousAt_snd.tendsto.eventually (L.open_domain.eventually_mem hx),
    continuousAt_fst.tendsto.eventually (isOpen_ball.eventually_mem (mem_ball_self L.flow.radius_pos))]
    with p hv hy ht
  let z := L.flow.value (p.1,chartAt E a p.2)
  have hz : z ∈ (chartAt E a).target := L.flow.inside _ _ ht hy.2
  have ht' : DifferentiableAt ℂ (change a x) z := by
    have h := A a x (L.value p) ((chartAt E a).map_target hz) hv
    rw [show chartAt E a (L.value p) = z from (chartAt E a).right_inv hz] at h
    exact h.differentiableAt (by simp)
  have eq : coefficient Z x (chartAt E x (L.value p)) =
      fderiv ℂ (change a x) z (coefficient Z a z) := by
    unfold coefficient
    rw [atFrame_chart E x _ hv]
    have u := transform A ((chartAt E a).map_target hz) hv (Z.val (L.value p))
    rw [(chartAt E a).right_inv hz] at u
    exact u.symm
  rw [eq]
  exact ht'.hasFDerivAt.comp_hasDerivAt p.1 (L.flow.equation _ _ ht hy.2)

lemma agree (A : ComplexAtlas E Y) {b x : Y} (M : Local Z b)
    (hx : x ∈ L.domain) (hy : x ∈ M.domain) : L.value =ᶠ[𝓝 (0,x)] M.value := by
  have c₁ : Tendsto L.value (𝓝 (0,x)) (𝓝 x) := by
    simpa only [L.initial hx] using (L.continuous hx).tendsto
  have c₂ : Tendsto M.value (𝓝 (0,x)) (𝓝 x) := by
    simpa only [M.initial hy] using (M.continuous hy).tendsto
  have h₁ : ContinuousAt (chartAt E x ∘ L.value) (0,x) := by
    apply ContinuousAt.comp _ (L.continuous hx)
    rw [L.initial hx]
    exact (chartAt E x).continuousAt (mem_chart_source E x)
  have h₂ : ContinuousAt (chartAt E x ∘ M.value) (0,x) := by
    apply ContinuousAt.comp _ (M.continuous hy)
    rw [M.initial hy]
    exact (chartAt E x).continuousAt (mem_chart_source E x)
  have init : ∀ᶠ y in 𝓝 x, chartAt E x (L.value (0,y)) = chartAt E x (M.value (0,y)) := by
    filter_upwards [L.open_domain.eventually_mem hx, M.open_domain.eventually_mem hy] with y y₁ y₂
    rw [L.initial y₁, M.initial y₂]
  have h : ContDiffAt ℂ 1 (coefficient Z x) ((chartAt E x ∘ L.value) (0,x)) := by
    rw [Function.comp_apply,L.initial hx]
    exact (Z.property x).of_le (by simp)
  have eq := uniqueness h h₁ h₂ init (L.equation A hx) (M.equation A hy)
  have neighborhood := (chartAt E x).open_source.eventually_mem (mem_chart_source E x)
  filter_upwards [eq,c₁.eventually neighborhood,c₂.eventually neighborhood] with p e p₁ p₂
  exact (chartAt E x).injOn p₁ p₂ e

end Local

structure Motion (Z : holFields E Y) where
  F : ℂ × Y → Y
  chart : ∀ x : Y, ∃ L : Local Z x, F =ᶠ[𝓝 (0,x)] L.value

theorem glue [FiniteDimensional ℂ E] [CompactSpace Y] [T2Space Y]
    (A : ComplexAtlas E Y) (Z : holFields E Y) : Nonempty (Motion Z) := by
  let L := fun a : Y => Classical.choice (local_exists A Z a)
  have shrink (x : Y) : ∃ K ∈ 𝓝 x, IsClosed K ∧ K ⊆ (L x).domain :=
    exists_mem_nhds_isClosed_subset ((L x).open_domain.mem_nhds (L x).center_mem)
  choose K nh closed sub using shrink
  obtain ⟨I,cover⟩ := CompactSpace.elim_nhds_subcover K nh
  have idx (x : Y) : ∃ a ∈ I, x ∈ K a := by
    obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp (show x ∈ ⋃ a ∈ I, K a by rw [cover]; exact mem_univ x)
    exact ⟨a,ha,hx⟩
  choose i hi hK using idx
  refine ⟨⟨fun p => (L (i p.2)).value p,?_⟩⟩
  intro x
  refine ⟨L x,?_⟩
  have h : ∀ᶠ p in 𝓝 ((0 : ℂ),x), ∀ a ∈ (I : Set Y),
      p.2 ∈ K a → (L a).value p = (L x).value p := by
    apply (eventually_all_finite I.finite_toSet).mpr
    intro a _
    by_cases h : x ∈ K a
    · filter_upwards [(L a).agree A (L x) (sub a h) (L x).center_mem] with p hp
      exact fun _ => hp
    · filter_upwards [continuousAt_snd.tendsto.eventually
        ((closed a).isOpen_compl.eventually_mem h)] with p hp
      exact fun bad => False.elim (hp bad)
  exact h.mono fun p hp => hp (i p.2) (hi p.2) (hK p.2)

namespace Motion

variable (M : Motion Z)

lemma initial (x : Y) : M.F (0,x) = x := by
  obtain ⟨L,hL⟩ := M.chart x
  exact hL.self_of_nhds.trans (L.initial L.center_mem)

lemma continuous (x : Y) : ContinuousAt M.F (0,x) := by
  obtain ⟨L,hL⟩ := M.chart x
  exact (L.continuous L.center_mem).congr_of_eventuallyEq hL

lemma limit (x : Y) : Tendsto M.F (𝓝 (0,x)) (𝓝 x) := by
  simpa only [M.initial x] using (M.continuous x).tendsto

lemma equation (A : ComplexAtlas E Y) (x : Y) :
    ∀ᶠ p in 𝓝 ((0 : ℂ),x), HasDerivAt (fun t => chartAt E x (M.F (t,p.2)))
      (coefficient Z x (chartAt E x (M.F p))) p.1 := by
  obtain ⟨L,hL⟩ := M.chart x
  filter_upwards [eventually_eventually_nhds.mpr hL,L.equation A L.center_mem] with p hp he
  rw [show M.F p = L.value p from hp.self_of_nhds]
  apply he.congr_of_eventuallyEq
  have hq : ContinuousAt (fun t => (t,p.2)) p.1 := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hq.tendsto.eventually hp] with t ht
  exact congrArg (chartAt E x) ht

/-- Uniqueness with auxiliary parameters gives the group law as a germ. -/
lemma addition (A : ComplexAtlas E Y) (x : Y) :
    ∀ᶠ p in 𝓝 ((0 : ℂ),(0 : ℂ),x),
      M.F (p.1,M.F p.2) = M.F (p.1 + p.2.1,p.2.2) := by
  let b : ℂ × Y := (0,x)
  let k₁ := fun p : ℂ × ℂ × Y => (p.1,M.F p.2)
  let k₂ := fun p : ℂ × ℂ × Y => (p.1 + p.2.1,p.2.2)
  have k₁lim : Tendsto k₁ (𝓝 (0,b)) (𝓝 (0,x)) :=
    continuousAt_fst.tendsto.prodMk_nhds ((M.limit x).comp continuousAt_snd.tendsto)
  have k₂lim : Tendsto k₂ (𝓝 (0,b)) (𝓝 (0,x)) := by
    have h : ContinuousAt k₂ (0,b) := by unfold k₂; fun_prop
    simpa only [k₂,b,add_zero] using h.tendsto
  let R := fun p => chartAt E x (M.F (k₁ p))
  let S := fun p => chartAt E x (M.F (k₂ p))
  have hr : ContinuousAt R (0,b) := by
    unfold ContinuousAt R
    rw [show k₁ (0,b) = (0,x) by simp [k₁,b,M.initial],M.initial]
    exact ((chartAt E x).continuousAt (mem_chart_source E x)).tendsto.comp
      ((M.limit x).comp k₁lim)
  have hs : ContinuousAt S (0,b) := by
    unfold ContinuousAt S
    rw [show k₂ (0,b) = (0,x) by simp [k₂,b],M.initial]
    exact ((chartAt E x).continuousAt (mem_chart_source E x)).tendsto.comp
      ((M.limit x).comp k₂lim)
  have init : ∀ᶠ y in 𝓝 b, R (0,y) = S (0,y) := by
    filter_upwards with y
    simp [R,S,k₁,k₂,M.initial]
  have cz : ContDiffAt ℂ 1 (coefficient Z x) (R (0,b)) := by
    unfold R
    rw [show k₁ (0,b) = (0,x) by simp [k₁,b,M.initial],M.initial]
    exact (Z.property x).of_le (by simp)
  have d₁ : ∀ᶠ p in 𝓝 (0,b), HasDerivAt (fun t => R (t,p.2))
      (coefficient Z x (R p)) p.1 := k₁lim.eventually (M.equation A x)
  have d₂ : ∀ᶠ p in 𝓝 (0,b), HasDerivAt (fun t => S (t,p.2))
      (coefficient Z x (S p)) p.1 := by
    filter_upwards [k₂lim.eventually (M.equation A x)] with p hp
    have dt : HasDerivAt (fun t => t + p.2.1) 1 p.1 := (hasDerivAt_id p.1).add_const _
    have d := hp.scomp p.1 dt
    rw [one_smul] at d
    exact d
  have eq := uniqueness cz hr hs init d₁ d₂
  have n := (chartAt E x).open_source.eventually_mem (mem_chart_source E x)
  filter_upwards [eq, ((M.limit x).comp k₁lim).eventually n,
    ((M.limit x).comp k₂lim).eventually n] with p e h₁ h₂
  exact (chartAt E x).injOn h₁ h₂ e

lemma inverse [CompactSpace Y] (A : ComplexAtlas E Y) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ y : Y, M.F (-t,M.F (t,y)) = y ∧ M.F (t,M.F (-t,y)) = y := by
  let P := fun t : ℂ => ∀ y : Y, M.F (-t,M.F (t,y)) = y
  have h : ∀ᶠ t in 𝓝 0, P t := by
    have ev : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ y ∈ univ, M.F (-t,M.F (t,y)) = y := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro y _
      have h : ContinuousAt (fun p : ℂ × Y => (-p.1,p)) (0,y) :=
        continuousAt_fst.neg.prodMk continuousAt_id
      have lim : Tendsto (fun p : ℂ × Y => (-p.1,p)) (𝓝 (0,y)) (𝓝 (0,0,y)) := by
        simpa only [neg_zero] using h.tendsto
      filter_upwards [lim.eventually (M.addition A y)] with p hp
      exact hp.trans (by simp only [neg_add_cancel,M.initial])
    exact ev.mono fun _ ht y => ht y (mem_univ _)
  have lim : Tendsto (fun t : ℂ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℂ))
  filter_upwards [h,lim.eventually h] with t ht ht'
  exact fun y => ⟨ht y, by simpa only [neg_neg] using ht' y⟩

end Motion

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

def coordinates (F : V × Y → Y) (x : Y) (p : V × E) : E :=
  chartAt E x (F (p.1,(chartAt E x).symm p.2))

/-- A family through the identity, jointly holomorphic in an open
neighborhood of every point of the zero slice. -/
def Regular (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E Y]
    (F : V × Y → Y) : Prop :=
  (∀ x, F (0,x) = x) ∧ ∀ x,
    ∀ᶠ p in 𝓝 ((0 : V),origin E x),
      F (p.1,(chartAt E x).symm p.2) ∈ (chartAt E x).source ∧
      DifferentiableAt ℂ (coordinates F x) p

lemma coordinates_zero {F : V × Y → Y} (h : Regular E F) (x : Y) :
    coordinates F x ((0 : V),origin E x) = origin E x := by
  unfold coordinates
  rw [back_origin,h.1]
  rfl

omit [NormedSpace ℂ E] [NormedSpace ℂ V] in
lemma coordinates_id (x : Y) :
    coordinates (Prod.snd : V × Y → Y) x =ᶠ[𝓝 (0,origin E x)]
    (Prod.snd : V × E → E) := by
  filter_upwards [continuousAt_snd.tendsto.eventually ((chartAt E x).open_target.eventually_mem
    ((chartAt E x).map_source (mem_chart_source E x)))] with p hp
  exact (chartAt E x).right_inv hp

lemma regular_id : Regular E (Prod.snd : V × Y → Y) := by
  refine ⟨fun _ => rfl,?_⟩
  intro x
  have n := (chartAt E x).open_target.eventually_mem ((chartAt E x).map_source (mem_chart_source E x))
  filter_upwards [continuousAt_snd.tendsto.eventually n,
    eventually_eventually_nhds.mpr (coordinates_id (V := V) (E := E) x)] with p hp he
  exact ⟨(chartAt E x).map_target hp,differentiableAt_snd.congr_of_eventuallyEq he⟩

lemma Motion.form (M : Motion Z) (x : Y) :
    ∃ L : Local Z x, ∀ᶠ p in 𝓝 ((0 : ℂ),origin E x),
      M.F (p.1,(chartAt E x).symm p.2) ∈ (chartAt E x).source ∧
      p.1 ∈ ball 0 L.flow.radius ∧ p.2 ∈ L.U ∧ coordinates M.F x p = L.flow.value p := by
  obtain ⟨L,eq⟩ := M.chart x
  refine ⟨L,?_⟩
  have td : Tendsto (fun p : ℂ × E => (p.1,(chartAt E x).symm p.2))
      (𝓝 (0,origin E x)) (𝓝 (0,x)) := continuousAt_fst.tendsto.prodMk_nhds
        ((back_limit E (mem_chart_source E x)).comp continuousAt_snd.tendsto)
  filter_upwards [td.eventually eq,(isOpen_ball.prod L.openU).eventually_mem
    (show ((0 : ℂ),origin E x) ∈ ball 0 L.flow.radius ×ˢ L.U from ⟨mem_ball_self L.flow.radius_pos,L.center⟩)]
    with p h h'
  have hl : M.F (p.1,(chartAt E x).symm p.2) = (chartAt E x).symm (L.flow.value p) := by
    trans L.value (p.1,(chartAt E x).symm p.2)
    · exact h
    · unfold Local.value
      rw [(chartAt E x).right_inv (L.inside h'.2)]
  have hz := L.flow.inside p.1 p.2 h'.1 h'.2
  unfold coordinates
  rw [hl]
  exact ⟨(chartAt E x).map_target hz,h'.1,h'.2,(chartAt E x).right_inv hz⟩

lemma Motion.regular (M : Motion Z) : Regular E M.F := by
  refine ⟨M.initial,?_⟩
  intro x
  obtain ⟨L,h⟩ := M.form x
  filter_upwards [eventually_eventually_nhds.mpr h] with p hp
  obtain ⟨ha,hb,hc,_⟩ := hp.self_of_nhds
  have hd := L.flow.holomorphic.differentiableAt ((isOpen_ball.prod L.openU).mem_nhds
    (show p ∈ _ from ⟨hb,hc⟩))
  exact ⟨ha,hd.congr_of_eventuallyEq (hp.mono fun _ hh => hh.2.2.2)⟩

lemma Motion.derivative (M : Motion Z) (x : Y) (u : ℂ) (v : E) :
    fderiv ℂ (coordinates M.F x) (0,origin E x) (u,v) = u • Z.val x + v := by
  obtain ⟨L,h⟩ := M.form x
  have eq : coordinates M.F x =ᶠ[𝓝 (0,origin E x)] L.flow.value := h.mono fun _ hh => hh.2.2.2
  rw [eq.fderiv_eq,show (u,v) = u • ((1 : ℂ),(0 : E)) + (0,v) by simp, map_add, map_smul]
  have t := L.flow.time_derivative L.openU (mem_ball_self L.flow.radius_pos) L.center
  rw [L.flow.initial _ L.center] at t
  rw [t, L.flow.initial_derivative L.openU L.center, show coefficient Z x (origin E x) = Z.val x
    from atFrame_origin E _ _]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

def next (G : W × Y → Y) (k : V →L[ℂ] W) (F : V × Y → Y) (p : V × Y) :=
  G (k p.1,F p)

lemma compose {F : V × Y → Y} {G : W × Y → Y} (k : V →L[ℂ] W)
    (hf : Regular E F) (hg : Regular E G) :
    Regular E (next G k F) ∧ ∀ (x : Y) (u : V) (v : E),
    fderiv ℂ (coordinates (next G k F) x) (0,origin E x) (u,v) =
      fderiv ℂ (coordinates G x) (0,origin E x)
        (k u,fderiv ℂ (coordinates F x) (0,origin E x) (u,v)) := by
  let L := k.comp (ContinuousLinearMap.fst ℂ V E)
  let J := fun (x : Y) (p : V × E) => (L p,coordinates F x p)
  have j0 (x : Y) : J x (0,origin E x) = (0,origin E x) := by
    simp [J,L,coordinates_zero hf]
  have lim (x : Y) : Tendsto (J x) (𝓝 (0,origin E x)) (𝓝 (0,origin E x)) := by
    have hj : ContinuousAt (J x) (0,origin E x) :=
      L.continuous.continuousAt.prodMk (hf.2 x).self_of_nhds.2.continuousAt
    simpa only [j0] using hj.tendsto
  have eq (x : Y) : coordinates (next G k F) x =ᶠ[𝓝 (0,origin E x)] coordinates G x ∘ J x := by
    filter_upwards [hf.2 x] with p hp
    unfold coordinates J next
    simp only [Function.comp_apply,coordinates,(chartAt E x).left_inv hp.1]
    rfl
  constructor
  · refine ⟨fun x => by simp [next,hf.1,hg.1],?_⟩
    intro x
    filter_upwards [hf.2 x,(lim x).eventually (hg.2 x),eventually_eventually_nhds.mpr (eq x)]
      with p hp hq he
    have r := hq.1
    simp only [J,coordinates,(chartAt E x).left_inv hp.1] at r
    exact ⟨r,(hq.2.comp p (L.differentiableAt.prodMk hp.2)).congr_of_eventuallyEq he⟩
  · intro x u v
    have hj := L.hasFDerivAt.prodMk (hf.2 x).self_of_nhds.2.hasFDerivAt
    have hg' : DifferentiableAt ℂ (coordinates G x) (J x (0,origin E x)) := by
      rw [j0]
      exact (hg.2 x).self_of_nhds.2
    have hd : HasFDerivAt (J x) _ (0,origin E x) := hj
    rw [(eq x).fderiv_eq,(hg'.hasFDerivAt.comp _ hd).fderiv,j0]
    rfl

/-- The vertices of the list need not commute, since the derivative is
computed at the common zero of the time parameters. -/
theorem compose_motions [CompactSpace Y] {ι : Type*} [Fintype ι]
    (A : ComplexAtlas E Y) (X : ι → holFields E Y) (M : ∀ i, Motion (X i)) (l : List ι) :
    ∃ F G : (ι → ℂ) × Y → Y, Regular E F ∧ Regular E G ∧
      (∀ᶠ t in 𝓝 (0 : ι → ℂ), ∀ y, G (t,F (t,y)) = y ∧ F (t,G (t,y)) = y) ∧
      ∀ x u v, fderiv ℂ (coordinates F x) (0,origin E x) (u,v) =
        (l.map fun i => u i • (X i).val x).sum + v := by
  induction l with
  | nil =>
    refine ⟨Prod.snd,Prod.snd,regular_id,regular_id,Eventually.of_forall fun _ _ => ⟨rfl,rfl⟩,?_⟩
    intro x u v
    rw [(coordinates_id x).fderiv_eq,fderiv_snd,List.map_nil,List.sum_nil,zero_add]
    rfl
  | cons i l ih =>
    obtain ⟨F,G,hf,hg,inv,der⟩ := ih
    let k : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    let one := (M i).F
    let back := next one (-k) Prod.snd
    have p := compose k hf (M i).regular
    have q : Regular E back := (compose (-k) regular_id (M i).regular).1
    refine ⟨next one k F,next G (ContinuousLinearMap.id ℂ _) back,p.1,
      (compose _ q hg).1,?_,?_⟩
    · have lim : Tendsto k (𝓝 0) (𝓝 0) := by simpa using k.continuous.tendsto 0
      filter_upwards [inv,lim.eventually ((M i).inverse A)] with t ht hm
      intro y
      change G (t,one (-k t,one (k t,F (t,y)))) = y ∧
        one (k t,F (t,G (t,one (-k t,y)))) = y
      rw [show one (-k t,one (k t,F (t,y))) = F (t,y) from (hm _).1,(ht _).1,(ht _).2]
      exact ⟨rfl,(hm y).2⟩
    · intro x u v
      rw [p.2,(M i).derivative,der,List.map_cons,List.sum_cons,add_assoc]
      rfl

end ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent
