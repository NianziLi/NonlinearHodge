import NonlinearBKNMorphism.Geometry.HodgeVariation.DifferentialSpace
open Filter Topology NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

namespace DifferentialPeriod

theorem real_part_rigid {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (h : ∀ᶠ w in 𝓝 z, (f w).re ≤ (f z).re) : ∀ᶠ w in 𝓝 z, f w = f z := by
  obtain hs | ho := hf.eventually_constant_or_nhds_le_map_nhds
  · exact hs
  have hle : ∀ᶠ w in 𝓝 (f z), w.re ≤ (f z).re := by
    apply Filter.Eventually.filter_mono ho
    rw [eventually_map]
    exact h
  let q := fun t : ℝ => f z + t
  have hq : Tendsto q (𝓝[>] (0:ℝ)) (𝓝 (f z)) := by
    have hq' : Continuous q := continuous_const.add Complex.continuous_ofReal
    simpa [q] using (hq'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t,ht,ht0⟩ := ((hq.eventually hle).and
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)).exists
  simp [q,ht0.not_ge] at ht

theorem constant_real [ConnectedSpace X] [CompactSpace X] (u : X → ℝ)
    (hu : ∀ x, ∃ F : ℂ → ℂ, AnalyticAt ℂ F (chartAt ℂ x x) ∧
      ∀ᶠ y in 𝓝 x, u y = (F (chartAt ℂ x y)).re) (x y : X) : u x = u y := by
  have hc : Continuous u := by
    apply continuous_iff_continuousAt.mpr
    intro a
    obtain ⟨F,hF,he⟩ := hu a
    have h : ContinuousAt (fun b => (F (chartAt ℂ a b)).re) a :=
      Complex.continuous_re.continuousAt.comp (hF.continuousAt.comp
        ((chartAt ℂ a).continuousAt (mem_chart_source ℂ a)))
    exact h.congr (show (fun b => (F (chartAt ℂ a b)).re) =ᶠ[𝓝 a] u from
      he.mono (fun _ he' => he'.symm))
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have hC : IsClopen {b | u b = u a} := by
    refine ⟨isClosed_eq hc continuous_const,isOpen_iff_mem_nhds.mpr ?_⟩
    intro b hb
    change u b = u a at hb
    obtain ⟨F,hF,he⟩ := hu b
    let e := chartAt ℂ b
    have hm : b ∈ e.source := mem_chart_source ℂ b
    have ht : Tendsto e.symm (𝓝 (e b)) (𝓝 b) := by
      simpa only [e.left_inv hm] using (e.continuousAt_symm (e.map_source hm)).tendsto
    have hl : ∀ᶠ z in 𝓝 (e b), (F z).re ≤ (F (e b)).re := by
      filter_upwards [ht.eventually he,e.open_target.mem_nhds (e.map_source hm)] with z hz hd
      change u (e.symm z) = (F (e (e.symm z))).re at hz
      rw [e.right_inv hd] at hz
      rw [← hz,← he.self_of_nhds,hb]
      exact ha (Set.mem_univ _)
    filter_upwards [he,(e.continuousAt hm).eventually (real_part_rigid hF hl)] with c hw hw'
    rw [hw,hw',← he.self_of_nhds,hb]
  have ht := hC.eq_univ ⟨a,rfl⟩
  have he (b : X) : u b = u a := Set.eq_univ_iff_forall.mp ht b
  exact (he x).trans (he y).symm

end DifferentialPeriod
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end


open Filter Topology NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

namespace DifferentialPeriod
omit [ChartedSpace ℂ X] in
def Compatible (F : X → X → ℂ) : Prop :=
  ∀ y, ∀ᶠ z in 𝓝 y, ∀ᶠ w in 𝓝 z, F y w - F y z = F z w - F z z

section
omit [ChartedSpace ℂ X]
variable {F : X → X → ℂ} (hF : Compatible F) {x y z : X}

def Lift (F : X → X → ℂ) (p : I → X) (u : I → ℂ) : Prop :=
  ∀ t, ∀ᶠ r in 𝓝 t, u r - u t = F (p t) (p r) - F (p t) (p t)

include hF in
theorem exists_lift (p : Path x y) :
    ∃ u, Lift F p u ∧ u 0 = 0 := by
  let g := fun (t s : I) => F (p t) (p s)
  have hl (t : I) : ∀ᶠ s in 𝓝 t, ∀ᶠ u in 𝓝 s, g t u - g t s = g s u - g s s := by
    filter_upwards [(p.continuous.tendsto t).eventually (hF (p t))] with s hs
    exact (p.continuous.tendsto s).eventually hs
  obtain ⟨H,hH⟩ := develop g hl
  refine ⟨fun t => H t - H 0, ?_, sub_self _⟩
  intro t
  simp only [sub_sub_sub_cancel_right]
  exact hH t

def val (hF : Compatible F) (p : Path x y) : I → ℂ := (exists_lift hF p).choose

theorem lift_val (p : Path x y) : Lift F p (val hF p) :=
  (exists_lift hF p).choose_spec.1

theorem val_zero (p : Path x y) : val hF p 0 = 0 :=
  (exists_lift hF p).choose_spec.2

omit [TopologicalSpace X] in
theorem Lift.diff {p : I → X} {u v : I → ℂ} (hu : Lift F p u) (hv : Lift F p v) (a b : I) :
    u b - u a = v b - v a := by
  have hl : IsLocallyConstant (fun t => u t - v t) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    filter_upwards [hu t,hv t] with r h h'
    exact sub_eq_sub_iff_sub_eq_sub.mpr (h.trans h'.symm)
  exact sub_eq_sub_iff_sub_eq_sub.mp (hl.apply_eq_of_preconnectedSpace b a)

omit [TopologicalSpace X] in
theorem Lift.comp {p : I → X} {u : I → ℂ} (hu : Lift F p u) {τ : I → I}
    (hτ : Continuous τ) {q : I → X} (he : ∀ t, p (τ t) = q t) :
    Lift F q (u ∘ τ) := by
  intro t
  filter_upwards [(hτ.tendsto t).eventually (hu (τ t))] with r hr
  simp only [Function.comp_apply,hr,he]

def inc (hF : Compatible F) (p : Path x y) := val hF p 1

theorem inc_trans (p : Path x y) (q : Path y z) :
    inc hF (p.trans q) = inc hF p + inc hF q := by
  let a : I → I := fun t => ⟨t.val / 2,by constructor <;> linarith [t.2.1,t.2.2]⟩
  let b : I → I := fun t => ⟨(t.val + 1) / 2,by constructor <;> linarith [t.2.1,t.2.2]⟩
  have ha (t : I) : p.trans q (a t) = p t := by
    rw [← Path.extend_extends',Path.extend_trans_of_le_half _ _ (by dsimp [a]; linarith [t.2.2])]
    rw [show 2 * (a t).val = t.val by dsimp [a]; ring,Path.extend_extends']
  have hb (t : I) : p.trans q (b t) = q t := by
    rw [← Path.extend_extends',Path.extend_trans_of_half_le _ _ (by dsimp [b]; linarith [t.2.1])]
    rw [show 2 * (b t).val - 1 = t.val by dsimp [b]; ring,Path.extend_extends']
  have ea := ((lift_val hF (p.trans q)).comp (show Continuous a by unfold a; fun_prop) ha).diff
    (lift_val hF p) 0 1
  have eb := ((lift_val hF (p.trans q)).comp (show Continuous b by unfold b; fun_prop) hb).diff
    (lift_val hF q) 0 1
  have h0 : a 0 = 0 := Subtype.ext (by norm_num [a])
  have h1 : b 1 = 1 := Subtype.ext (by norm_num [b])
  have hm : a 1 = b 0 := Subtype.ext (by norm_num [a,b])
  simp only [Function.comp_apply,h0,h1,hm,val_zero,sub_zero] at ea eb
  unfold inc
  rw [← ea,← eb]
  abel

theorem inc_symm (p : Path x y) : inc hF p.symm = -inc hF p := by
  have e := ((lift_val hF p).comp unitInterval.continuous_symm
    (q := p.symm) (fun _ => rfl)).diff (lift_val hF p.symm) 0 1
  simp only [Function.comp_apply,unitInterval.symm_one,unitInterval.symm_zero,
    val_zero,sub_zero,zero_sub] at e
  exact e.symm

theorem inc_local (p : Path x y) (a : X)
    (ha : ∀ t, ∀ᶠ w in 𝓝 (p t), F a w - F a (p t) = F (p t) w - F (p t) (p t)) :
    inc hF p = F a y - F a x := by
  have hl : Lift F p (F a ∘ p) := fun t => (p.continuous.tendsto t).eventually (ha t)
  have e := (lift_val hF p).diff hl 0 1
  simpa only [inc,Function.comp_apply,val_zero,sub_zero,p.source,p.target] using e

/-- A primitive on a common coordinate patch computes the difference
along a connected interval of parameters. -/
theorem val_local (p : Path x y) {U : Set I} (hU : IsPreconnected U)
    {r t : I} (hr : r ∈ U) (ht : t ∈ U) (a : X)
    (ha : ∀ j ∈ U, ∀ᶠ w in 𝓝 (p j), F a w - F a (p j) = F (p j) w - F (p j) (p j)) :
    val hF p r - val hF p t = F a (p r) - F a (p t) := by
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  have hl : IsLocallyConstant (fun j : U => val hF p j.val - F a (p j.val)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro j
    have hc : Tendsto (fun k : U => k.val) (𝓝 j) (𝓝 j.val) := continuous_subtype_val.tendsto _
    filter_upwards [hc.eventually (lift_val hF p j.val),
      hc.eventually ((p.continuous.tendsto j.val).eventually (ha _ j.property))] with k h h'
    exact sub_eq_sub_iff_sub_eq_sub.mpr (h.trans h'.symm)
  exact sub_eq_sub_iff_sub_eq_sub.mp (hl.apply_eq_of_preconnectedSpace ⟨r,hr⟩ ⟨t,ht⟩)

/-- Normalized lifts vary by a single local primitive on neighboring paths.
This uses only the joint continuity of the homotopy. -/
theorem homotopy_lift {p q : Path x y} (H : Path.Homotopy p q) (s t : I) :
    ∀ᶠ u in 𝓝 s, val hF (H.eval u) t - val hF (H.eval s) t =
      F (H (s,t)) (H (u,t)) - F (H (s,t)) (H (s,t)) := by
  let P := fun r : I => ∀ᶠ u in 𝓝 s, val hF (H.eval u) r - val hF (H.eval s) r =
    F (H (s,r)) (H (u,r)) - F (H (s,r)) (H (s,r))
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro r
    let a := H (s,r)
    let D := {z | ∀ᶠ w in 𝓝 z, F a w - F a z = F z w - F z z}
    have hr : H ⁻¹' D ∈ 𝓝 (s,r) := (H.continuous.tendsto (s,r)) (show D ∈ 𝓝 (H (s,r)) from hF a)
    obtain ⟨V,hV,W,hW,hs⟩ := mem_nhds_prod_iff.mp hr
    obtain ⟨c,d,hrs,hu,hw⟩ := exists_Icc_mem_subset_of_mem_nhds hW
    let U := Set.Icc c d
    have hU : IsPreconnected U := isPreconnected_Icc
    have cover (v) (hv : v ∈ V) (i) (hi : i ∈ U) : H (v,i) ∈ D := hs ⟨hv,hw hi⟩
    have rs : r ∈ U := hrs
    have sv := mem_of_mem_nhds hV
    filter_upwards [hu] with j hj
    have ht : Tendsto (fun u => H (u,j)) (𝓝 s) (𝓝 (H (s,j))) :=
      (H.continuous.comp (continuous_id.prodMk continuous_const)).tendsto _
    have ht' : ∀ᶠ u in 𝓝 s,
        (val hF (H.eval u) j - val hF (H.eval s) j =
          F (H (s,j)) (H (u,j)) - F (H (s,j)) (H (s,j))) ↔
        (val hF (H.eval u) r - val hF (H.eval s) r =
          F (H (s,r)) (H (u,r)) - F (H (s,r)) (H (s,r))) := by
      filter_upwards [hV,ht.eventually (cover s sv j hj)] with u hv hh
      have eu : val hF (H.eval u) j - val hF (H.eval u) r =
          F a (H (u,j)) - F a (H (u,r)) :=
        val_local hF (H.eval u) hU hj rs a (cover u hv)
      have es : val hF (H.eval s) j - val hF (H.eval s) r =
          F a (H (s,j)) - F a (H (s,r)) :=
        val_local hF (H.eval s) hU hj rs a (cover s sv)
      change F a (H (u,j)) - F a (H (s,j)) = _ at hh
      rw [← hh,sub_eq_iff_eq_add.mp eu,sub_eq_iff_eq_add.mp es]
      change _ ↔ _ = F a (H (u,r)) - F a (H (s,r))
      constructor <;> intro he <;> linear_combination he
    exact propext (eventually_congr ht')
  have h0 : P 0 := by
    apply Eventually.of_forall
    intro u
    rw [val_zero,val_zero,H.source,H.source,sub_self,sub_self]
  exact (show P t from hl.apply_eq_of_preconnectedSpace 0 t ▸ h0)

theorem inc_homotopic {p q : Path x y} (h : Path.Homotopic p q) :
    inc hF p = inc hF q := by
  obtain ⟨H⟩ := h
  have hl : IsLocallyConstant (fun s => inc hF (H.eval s)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro s
    filter_upwards [homotopy_lift hF H s 1] with u hu
    rw [H.target,H.target,sub_self] at hu
    exact sub_eq_zero.mp hu
  simpa only [H.eval_zero,H.eval_one] using hl.apply_eq_of_preconnectedSpace 0 1

def period (hF : Compatible F) (x : X) : ↥(realPeriodSpace x) :=
  ⟨fun p => (inc hF p).re,
    fun _ _ h => congrArg Complex.re (inc_homotopic hF h),
    fun p q => by simp only [inc_trans,Complex.add_re]⟩

end
end DifferentialPeriod
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end

open Filter Topology NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

namespace DifferentialPeriod

theorem local_primitive {ω : X → X → ℂ} (hω : IsHolomorphicDifferential ω) (y : X) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u (chartAt ℂ y y) ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ y y), HasDerivAt u (ω y ((chartAt ℂ y).symm z)) z := by
  let e := chartAt ℂ y
  have h := hω.1 y y (mem_chart_source ℂ y)
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp h.eventually_analyticAt
  have hd : DifferentiableOn ℂ (ω y ∘ e.symm) (Metric.ball (e y) r) :=
    fun _ hz => (show AnalyticAt ℂ _ _ from hU hz).differentiableAt.differentiableWithinAt
  obtain ⟨u,hu⟩ := hd.isExactOn_ball
  have hdu : DifferentiableOn ℂ u (Metric.ball (e y) r) :=
    fun _ hz => (hu _ hz).differentiableAt.differentiableWithinAt
  exact ⟨u, hdu.analyticAt (Metric.ball_mem_nhds _ hr),
    Filter.eventually_of_mem (Metric.ball_mem_nhds _ hr) hu⟩

/-- Pull a local primitive back to the distinguished chart at a nearby point. -/
theorem deriv_transfer (h : ComplexAtlas X) {ω : X → X → ℂ}
    (hω : IsHolomorphicDifferential ω) {i : X} {u : ℂ → ℂ}
    (hu : ∀ᶠ z in 𝓝 (chartAt ℂ i i), HasDerivAt u (ω i ((chartAt ℂ i).symm z)) z) :
    ∀ᶠ y in 𝓝 i, ∀ᶠ z in 𝓝 (chartAt ℂ y y), HasDerivAt
      ((u ∘ chartAt ℂ i) ∘ (chartAt ℂ y).symm) (ω y ((chartAt ℂ y).symm z)) z := by
  let e := chartAt ℂ i
  have hi := mem_chart_source ℂ i
  filter_upwards [e.open_source.mem_nhds hi,(e.continuousAt hi).eventually hu.eventually_nhds]
    with y hy hv
  let v := chartAt ℂ y
  have hm := mem_chart_source ℂ y
  have hs : Tendsto v.symm (𝓝 (v y)) (𝓝 y) := by
    simpa only [v.left_inv hm] using (v.continuousAt_symm (v.map_source hm)).tendsto
  filter_upwards [hs.eventually (e.open_source.mem_nhds hy),v.open_target.mem_nhds (v.map_source hm),
    ((e.continuousAt hy).tendsto.comp hs).eventually hv] with z hz ht hd
  have hw : AnalyticAt ℂ (e ∘ v.symm) z := by
    have ha := h y i (v.symm z) (v.map_target ht) hz
    rwa [show chartAt ℂ y (v.symm z) = z from v.right_inv ht] at ha
  have hd' : HasDerivAt u (ω i (v.symm z)) ((e ∘ v.symm) z) := by
    change HasDerivAt u (ω i (e.symm (e (v.symm z)))) (e (v.symm z)) at hd
    rwa [e.left_inv hz] at hd
  have he := hω.2 y i (v.symm z) (v.map_target ht) hz
  rw [show chartAt ℂ y (v.symm z) = z from v.right_inv ht] at he
  rw [← he]
  exact hd'.comp z hw.differentiableAt.hasDerivAt

theorem primitives (h : ComplexAtlas X) {ω : X → X → ℂ} (hω : IsHolomorphicDifferential ω) :
    ∃ F : X → X → ℂ, IsPrimitiveAtlas F ∧ ∀ y, differentialOf F y y = ω y y := by
  choose u ha hu using local_primitive hω
  let F := fun y => u y ∘ chartAt ℂ y
  have he (y : X) : F y ∘ (chartAt ℂ y).symm =ᶠ[𝓝 (chartAt ℂ y y)] u y := by
    let e := chartAt ℂ y
    filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ y))] with z hz
    exact congrArg (u y) (e.right_inv hz)
  refine ⟨F,⟨fun y => (ha y).congr (he y).symm,?_⟩,?_⟩
  · intro i
    filter_upwards [deriv_transfer h hω (hu i)] with y hy
    let e := chartAt ℂ y
    have hm := mem_chart_source ℂ y
    have hd : ∀ᶠ z in 𝓝 (e y), HasDerivAt (fun w => F i (e.symm w) - u y w) 0 z := by
      filter_upwards [hy,hu y] with z hz hv
      have hsub := hz.sub hv
      rw [sub_self] at hsub
      exact hsub
    filter_upwards [e.open_source.mem_nhds hm,(e.continuousAt hm).eventually
      (constPrimitive hd)] with w hw hs
    rw [e.left_inv hw,e.left_inv hm] at hs
    exact sub_eq_sub_iff_sub_eq_sub.mp hs
  · intro y
    unfold differentialOf
    rw [(he y).deriv_eq,(hu y).self_of_nhds.deriv,
      (chartAt ℂ y).left_inv (mem_chart_source ℂ y)]

theorem realizes_period (h : ComplexAtlas X) {F : X → X → ℂ} (hF : IsPrimitiveAtlas F) (x : X) :
    Realizes (differentialOf F) (period hF.2 x).val := by
  apply hF.realizes h
  intro p
  refine ⟨fun r => (val hF.2 p r).re, ?_, ?_⟩
  · have hz : (val hF.2 p 0).re = 0 := congrArg Complex.re (val_zero hF.2 p)
    exact (congrArg (fun t => (val hF.2 p 1).re - t) hz).trans (sub_zero _)
  · intro t
    filter_upwards [lift_val hF.2 p t] with r hr
    rw [← Complex.sub_re,hr]

/-- Vanishing of the real periods gives a single-valued real primitive. -/
theorem exact_period [ConnectedSpace X] {F : X → X → ℂ} (hF : Compatible F)
    {x : X} (he : period hF x = 0) : ∃ u : X → ℝ,
      ∀ y, ∀ᶠ z in 𝓝 y, u z - u y = (F y z - F y y).re := by
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let p := PathConnectedSpace.somePath x
  let u := fun y => (inc hF (p y)).re
  refine ⟨u,?_⟩
  intro y
  obtain ⟨U,⟨hu,hU⟩,hw⟩ := (path_connected_basis y).mem_iff.mp (hF y)
  filter_upwards [hu] with z hz
  obtain ⟨q,hq⟩ := hU.joinedIn y (mem_of_mem_nhds hu) z hz
  have e : (inc hF (((p y).trans q).trans (p z).symm)).re = 0 :=
    congrFun (congrArg Subtype.val he) _
  rw [inc_trans,inc_trans,inc_symm,inc_local hF q y (fun t => hw (hq t)),
    Complex.add_re,Complex.add_re,Complex.neg_re] at e
  dsimp only [u]
  linarith

theorem zero_period [ConnectedSpace X] [CompactSpace X] {F : X → X → ℂ}
    (hF : IsPrimitiveAtlas F) {x : X} (he : period hF.2 x = 0) (y : X) :
    differentialOf F y y = 0 := by
  obtain ⟨u,hu⟩ := exact_period hF.2 he
  have hh (a : X) : ∃ G : ℂ → ℂ, AnalyticAt ℂ G (chartAt ℂ a a) ∧
      ∀ᶠ b in 𝓝 a, u b = (G (chartAt ℂ a b)).re := by
    let e := chartAt ℂ a
    refine ⟨fun z => F a (e.symm z) - F a a + (u a : ℂ),
      ((hF.1 a).sub analyticAt_const).add analyticAt_const,?_⟩
    filter_upwards [hu a,e.open_source.mem_nhds (mem_chart_source ℂ a)] with b hb hm
    rw [e.left_inv hm,Complex.add_re,Complex.ofReal_re,← hb,sub_add_cancel]
  let e := chartAt ℂ y
  have hm := mem_chart_source ℂ y
  have ht : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
    simpa only [e.left_inv hm] using (e.continuousAt_symm (e.map_source hm)).tendsto
  have hl : ∀ᶠ z in 𝓝 (e y), (F y (e.symm z)).re ≤ (F y (e.symm (e y))).re := by
    filter_upwards [ht.eventually (hu y)] with z hz
    rw [constant_real u hh (e.symm z) y,sub_self,Complex.sub_re] at hz
    rw [e.left_inv hm]
    exact (sub_eq_zero.mp hz.symm).le
  have ec : F y ∘ e.symm =ᶠ[𝓝 (e y)] fun _ => (F y ∘ e.symm) (e y) :=
    real_part_rigid (hF.1 y) hl
  exact ec.deriv_eq.trans (deriv_const _ _)

end DifferentialPeriod
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end

open Filter Topology NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

namespace DifferentialPeriod

def Represents (f : ↥(holomorphicDifferentials X)) {x : X}
    (v : ↥(realPeriodSpace x)) : Prop :=
  ∃ α, Realizes α v.val ∧ ∀ y, α y y = f.val y

theorem exists_rep (h : ComplexAtlas X) (x : X) (f : ↥(holomorphicDifferentials X)) :
    ∃ v : ↥(realPeriodSpace x), Represents f v := by
  obtain ⟨ω,hw,hf⟩ := f.property
  obtain ⟨F,hF,he⟩ := primitives h hw
  exact ⟨_,_,realizes_period h hF x,fun y => (he y).trans (hf y)⟩

def toPeriod (h : ComplexAtlas X) (x : X) : ↥(holomorphicDifferentials X) →ₗ[ℝ]
    ↥(realPeriodSpace x) where
  toFun f := (exists_rep h x f).choose
  map_add' f k := by
    obtain ⟨α,hα,eα⟩ := (exists_rep h x f).choose_spec
    obtain ⟨β,hβ,eβ⟩ := (exists_rep h x k).choose_spec
    obtain ⟨γ,hγ,eγ⟩ := (exists_rep h x (f + k)).choose_spec
    apply Subtype.ext
    funext p
    have e := hα.relation hβ hγ 1 1 (fun y => by simp [eγ,eα,eβ]) p
    simp only [one_mul] at e
    exact e
  map_smul' c f := by
    obtain ⟨α,hα,eα⟩ := (exists_rep h x f).choose_spec
    obtain ⟨γ,hγ,eγ⟩ := (exists_rep h x (c • f)).choose_spec
    apply Subtype.ext
    funext p
    have e := hα.relation hα hγ c 0 (fun y => by simp [eγ,eα,Complex.real_smul]) p
    simp only [zero_mul,add_zero] at e
    exact e

theorem toPeriod_eq (h : ComplexAtlas X) {x : X} {f : ↥(holomorphicDifferentials X)}
    {v : ↥(realPeriodSpace x)} (hv : Represents f v) : toPeriod h x f = v := by
  obtain ⟨α,hα,eα⟩ := (exists_rep h x f).choose_spec
  obtain ⟨β,hβ,eβ⟩ := hv
  apply Subtype.ext
  funext p
  have e := hβ.relation hβ hα 1 0 (fun y => by simp [eα,eβ]) p
  simp only [one_mul,zero_mul,add_zero] at e
  exact e

theorem toPeriod_injective [ConnectedSpace X] [CompactSpace X] (h : ComplexAtlas X) (x : X) :
    Function.Injective (toPeriod h x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  obtain ⟨ω,hw,he⟩ := f.property
  obtain ⟨F,hF,hd⟩ := primitives h hw
  have eq : toPeriod h x f = period hF.2 x :=
    toPeriod_eq h ⟨_,realizes_period h hF x,fun y => (hd y).trans (he y)⟩
  apply Subtype.ext
  funext y
  exact ((hd y).trans (he y)).symm.trans (zero_period hF (eq.symm.trans hf) y)

theorem large_range [ConnectedSpace X] [CompactSpace X] [T2Space X] (h : ComplexAtlas X) (x : X) :
    ∃ d : ↥(realPeriodSpace x) →ₗ[ℝ] ℝ, LinearMap.ker d ≤ LinearMap.range (toPeriod h x) := by
  obtain ⟨d,hd⟩ := realized_kernel h x
  refine ⟨d,?_⟩
  intro v hv
  obtain ⟨α,hα⟩ := hd v hv
  exact ⟨⟨fun y => α y y, α,hα.1,fun _ => rfl⟩,toPeriod_eq h ⟨α,hα,fun _ => rfl⟩⟩

end DifferentialPeriod

open DifferentialPeriod in
theorem holomorphicDifferentials_rank [T2Space X] [CompactSpace X] {g : ℕ}
    (hx : ComplexAtlas X) (hg : HasGenus X g) :
    FiniteDimensional ℂ ↥(holomorphicDifferentials X) ∧
      Module.finrank ℂ ↥(holomorphicDifferentials X) = g := by
  let : ConnectedSpace X := hg.1
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨hfin,hr⟩ := rank_periods hg x
  let : FiniteDimensional ℝ ↥(realPeriodSpace x) := hfin
  let A := toPeriod hx x
  have hi : Function.Injective A := toPeriod_injective hx x
  let : FiniteDimensional ℝ ↥(holomorphicDifferentials X) := FiniteDimensional.of_injective A hi
  let : FiniteDimensional ℂ ↥(holomorphicDifferentials X) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  refine ⟨inferInstance,?_⟩
  obtain ⟨d,hd⟩ := large_range hx x
  have hk := Submodule.finrank_mono hd
  have hrk := d.finrank_range_add_finrank_ker
  have ht := (LinearMap.range d).finrank_le
  rw [Module.finrank_self] at ht
  have he := (LinearEquiv.ofInjective A hi).finrank_eq
  change Module.finrank ℝ ↥(LinearMap.ker d) ≤ Module.finrank ℝ ↥(LinearMap.range A) at hk
  have ha := LinearMap.finrank_le_finrank_of_injective hi
  have hu := Module.finrank_mul_finrank ℝ ℂ ↥(holomorphicDifferentials X)
  rw [Complex.finrank_real_complex] at hu
  omega

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end
