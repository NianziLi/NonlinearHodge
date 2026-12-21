import NonlinearBKNMorphism.Geometry.HolomorphicConnections.CompactFiberFlows
import NonlinearBKNMorphism.Geometry.KahlerFibrations.HolomorphicLineFlow
import NonlinearBKNMorphism.Geometry.KahlerFibrations.LocalTimeAction
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent
open NonlinearHodge.PaperGeometry MultiComplexRegularity

namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

/-- The coordinates of a holomorphic vector field in a holomorphic patch. -/
def patchField (Z : holFields (Coord n) Y) (d : Patch n Y) (x : Coord n) : Coord n :=
  let y := d.param x
  fderiv ℂ (reader d ∘ (chartAt (Coord n) y).symm) (chartAt (Coord n) y y) (Z.val y)

variable [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

local notation "IY" => 𝓘(ℂ, Coord n)
local notation "IT" => 𝓘(ℂ, ℂ)

omit [MeasurableSpace Y] in
private lemma dChart {y x : Y} (h : y ∈ (chartAt (Coord n) x).source) :
    MDifferentiableAt IY IY (chartAt (Coord n) x) y :=
  (contMDiffOn_chart.contMDiffAt ((chartAt (Coord n) x).open_source.mem_nhds h)).mdifferentiableAt
    (show (∞ : ℕ∞ω) ≠ 0 by simp)

omit [MeasurableSpace Y] in
private lemma dBack {x : Y} {p : Coord n} (h : p ∈ (chartAt (Coord n) x).target) :
    MDifferentiableAt IY IY (chartAt (Coord n) x).symm p :=
  (contMDiffOn_chart_symm.contMDiffAt
    ((chartAt (Coord n) x).open_target.mem_nhds h)).mdifferentiableAt
      (show (∞ : ℕ∞ω) ≠ 0 by simp)

omit [MeasurableSpace Y] in
private lemma preferredAtlas : ComplexAtlas (Coord n) Y := by
  intro a b x ha hb
  have h₁ : ContMDiffAt IY IY ∞ (chartAt (Coord n) a).symm (chartAt (Coord n) a x) :=
    contMDiffOn_chart_symm.contMDiffAt
      ((chartAt (Coord n) a).open_target.mem_nhds ((chartAt (Coord n) a).map_source ha))
  have h₂ : ContMDiffAt IY IY ∞ (chartAt (Coord n) b)
      ((chartAt (Coord n) a).symm (chartAt (Coord n) a x)) := by
    rw [(chartAt (Coord n) a).left_inv ha]
    exact contMDiffOn_chart.contMDiffAt ((chartAt (Coord n) b).open_source.mem_nhds hb)
  exact contMDiffAt_iff_contDiffAt.mp (h₂.comp _ h₁)

variable {Z : holFields (Coord n) Y} (M : Motion Z)

omit [MeasurableSpace Y] in
private lemma motion_joint (x : Y) :
    ∀ᶠ p in 𝓝 ((0 : ℂ),x), MDifferentiableAt ((IT).prod IY) IY M.F p := by
  let a := chartAt (Coord n) x
  let k := fun p : ℂ × Y => (p.1, a p.2)
  have ha : x ∈ a.source := mem_chart_source _ _
  have hk : ContinuousAt k (0,x) :=
    continuousAt_fst.prodMk ((a.continuousAt ha).comp continuousAt_snd)
  have ev : ∀ᶠ p in 𝓝 ((0 : ℂ),x),
      p.2 ∈ a.source ∧ M.F p ∈ a.source ∧ DifferentiableAt ℂ (coordinates M.F x) (k p) := by
    filter_upwards [continuousAt_snd.tendsto (a.open_source.mem_nhds ha),
      M.limit x (a.open_source.mem_nhds ha), hk.tendsto.eventually (M.regular.2 x)] with p hp hq hr
    exact ⟨hp,hq,hr.2⟩
  filter_upwards [eventually_eventually_nhds.mpr ev] with p hp
  have ht := hp.self_of_nhds
  have hk' : MDifferentiableAt ((IT).prod IY) 𝓘(ℂ,ℂ × Coord n) k p :=
    mdifferentiableAt_fst.prodMk_space ((dChart ht.1).comp p mdifferentiableAt_snd)
  have hw := (mdifferentiableAt_iff_differentiableAt.mpr ht.2.2).comp p hk'
  have he (q : ℂ × Y) (hq : q.2 ∈ a.source) :
      coordinates M.F x (k q) = a (M.F q) := by
    change a (M.F (q.1,a.symm (a q.2))) = _
    rw [a.left_inv hq]
  have ho : (coordinates M.F x ∘ k) p ∈ a.target := by
    rw [Function.comp_apply, he p ht.1]
    exact a.map_source ht.2.1
  apply ((dBack ho).comp p hw).congr_of_eventuallyEq
  filter_upwards [hp] with q hq
  simp only [Function.comp_apply, he q hq.1]
  exact (a.left_inv hq.2.1).symm

omit [MeasurableSpace Y] in
private lemma real_action [CompactSpace Y] :
    ∃ F : ℝ → Y → Y, (∀ᶠ t in 𝓝 (0:ℝ), ∀ y, F t y = M.F (t,y)) ∧
      (∀ t u y, F (t+u) y = F t (F u y)) ∧ (∀ t, MDifferentiable IY IY (F t)) := by
  let P : ℝ → Y → Y := fun t y => M.F (t,y)
  have hhol : ∀ᶠ t in 𝓝 (0:ℝ), MDifferentiable IY IY (P t) := by
    have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ (univ : Set Y), MDifferentiableAt IY IY (P t) y := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro y _
      have lim : Tendsto (fun p : ℝ × Y => ((p.1:ℂ),p.2)) (𝓝 (0,y)) (𝓝 (0,y)) := by
        simpa only [Function.comp_apply, Complex.ofReal_zero] using
          ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd).tendsto
            ((0:ℝ),y)
      filter_upwards [lim.eventually (motion_joint M y)] with p hp
      exact hp.comp p.2 (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    exact he.mono fun _ ht y => ht y (mem_univ _)
  have hadd : ∀ᶠ p in 𝓝 ((0:ℝ),(0:ℝ)), ∀ y ∈ (univ : Set Y),
      P (p.1+p.2) y = P p.1 (P p.2 y) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    have lim : Tendsto (fun p : (ℝ × ℝ) × Y => ((p.1.1:ℂ),(p.1.2:ℂ),p.2))
        (𝓝 ((0,0),y)) (𝓝 (0,0,y)) := by
      simpa only [Function.comp_apply, Complex.ofReal_zero] using
        ((Complex.continuous_ofReal.comp (continuous_fst.fst)).prodMk
          ((Complex.continuous_ofReal.comp (continuous_fst.snd)).prodMk continuous_snd)).tendsto
            (((0,0):ℝ × ℝ),y)
    filter_upwards [lim.eventually (M.addition preferredAtlas y)] with p hp
    simpa only [P, Complex.ofReal_add] using hp.symm
  have hall := hadd.and (continuousAt_fst.tendsto.eventually hhol)
  obtain ⟨δ,hδ,hsmall⟩ := Metric.eventually_nhds_iff.mp hall
  have small (t u : ℝ) (ht : |t| < δ) (hu : |u| < δ) := hsmall
    (show dist (t,u) ((0:ℝ),(0:ℝ)) < δ by
      simpa only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] using And.intro ht hu)
  have h0 : ∀ y, P 0 y = y := by simp [P,M.initial]
  obtain ⟨F,he,ha,hpow⟩ := exists_global_action P hδ h0
    (fun t u ht hu _ y => (small t u ht hu).1 y (mem_univ _))
  refine ⟨F,?_,ha,?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with t ht y
    rw [he t (by simpa [Metric.mem_ball, Real.dist_eq] using ht)]
  · intro t
    obtain ⟨m,hm0,ht,hm⟩ := hpow t
    rw [hm]
    have hs : MDifferentiable IY IY (P (t/(m:ℝ))) :=
      (small _ _ ht ht).2
    generalize P (t / (m : ℝ)) = g at hs ⊢
    clear hm ht hm0
    induction m with
    | zero => exact mdifferentiable_id
    | succ m ih =>
      rw [Function.iterate_succ]
      exact ih.comp hs

/-- Postcompose a local motion by a target chart and start in any
holomorphic family of initial values. -/
private lemma local_coordinates (d : Patch n Y) {f : Coord n → Y} {x : Coord n}
    (hf : ∀ᶠ u in 𝓝 x, MDifferentiableAt IY IY f u) (hd : f x ∈ chartSet d) :
    ContDiffAt ℂ ∞ (fun p : ℂ × Coord n => reader d (M.F (p.1,f p.2))) (0,x) := by
  let k : ℂ × Coord n → ℂ × Y := fun p => (p.1,f p.2)
  have hk : ContinuousAt k (0,x) :=
    continuousAt_fst.prodMk (hf.self_of_nhds.continuousAt.comp continuousAt_snd)
  have hk' : Tendsto (M.F ∘ k) (𝓝 (0,x)) (𝓝 (f x)) :=
    (M.limit (f x)).comp hk.tendsto
  have ev : ∀ᶠ p in 𝓝 ((0:ℂ),x),
      DifferentiableAt ℂ (fun p : ℂ × Coord n => reader d (M.F (p.1,f p.2))) p := by
    filter_upwards [hk.tendsto.eventually (motion_joint M (f x)),
      hk' (d.openImage.mem_nhds hd), continuousAt_snd.tendsto.eventually hf] with p hp hq hr
    have ht : MDifferentiableAt 𝓘(ℂ,ℂ × Coord n) ((IT).prod IY) k p :=
      (mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst).prodMk
        (hr.comp p (mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd))
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((readSpec d hq).2.2.comp p (hp.comp p ht))
  obtain ⟨U,hU,hopen,h0⟩ := mem_nhds_iff.mp ev
  exact (differentiableOn_contDiffOn_complex hopen (fun p hp =>
    (show DifferentiableAt ℂ _ p from hU hp).differentiableWithinAt)).contDiffAt
      (hopen.mem_nhds h0)

/-- At time zero the generator in the preferred chart is Z. Applying
the transition derivative expresses the same generator in d. -/
private lemma motion_velocity (d : Patch n Y) (y : Y) (hy : y ∈ chartSet d) :
    HasDerivAt (fun t : ℂ => reader d (M.F (t,y))) (patchField Z d (reader d y)) 0 := by
  let a := chartAt (Coord n) y
  have hx : y ∈ a.source := mem_chart_source _ _
  have h₁ : HasDerivAt (fun t : ℂ => a (M.F (t,y))) (Z.val y) 0 := by
    have h := (M.equation preferredAtlas y).self_of_nhds
    simp only [M.initial, coefficient, show chartAt (Coord n) y y = origin (Coord n) y from rfl,
      atFrame_origin] at h
    exact h
  have h₂ : DifferentiableAt ℂ (reader d ∘ a.symm) (a y) := by
    have hr : MDifferentiableAt IY IY (reader d) (a.symm (a y)) := by
      rw [a.left_inv hx]
      exact (readSpec d hy).2.2
    exact mdifferentiableAt_iff_differentiableAt.mp (hr.comp _ (dBack (a.map_source hx)))
  have h₃ : HasFDerivAt (reader d ∘ a.symm) (fderiv ℂ (reader d ∘ a.symm) (a y))
      (a (M.F (0,y))) := by
    rw [M.initial]
    exact h₂.hasFDerivAt
  unfold patchField
  rw [(readSpec d hy).2.1]
  apply (h₃.comp_hasDerivAt 0 h₁).congr_of_eventuallyEq
  have lim : Tendsto (fun t : ℂ => M.F (t,y)) (𝓝 0) (𝓝 y) :=
    (M.limit y).comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  filter_upwards [lim (a.open_source.mem_nhds hx)] with t ht
  exact congrArg (reader d) (a.left_inv ht).symm

include M in
private lemma field_hol (d : Patch n Y) : ContDiffOn ℂ ∞ (patchField Z d) d.dom := by
  let R := fun p : ℂ × Coord n => reader d (M.F (p.1,d.param p.2))
  have hs (x : Coord n) (hx : x ∈ d.dom) : ContDiffAt ℂ ∞ R (0,x) := by
    apply local_coordinates M d (f := d.param) _ ⟨x,hx,rfl⟩
    filter_upwards [d.openDom.mem_nhds hx] with y hy
    exact d.hol _ hy
  have he (x : Coord n) (hx : x ∈ d.dom) :
      patchField Z d x = fderiv ℂ R (0,x) (1,0) := by
    have h₁ := motion_velocity M d (d.param x) ⟨x,hx,rfl⟩
    rw [show reader d (d.param x) = x from (Classical.choose_spec (patchInverse d)).1 x hx] at h₁
    have h₂ : HasDerivAt (fun t : ℂ => (t,x)) (1,0) 0 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    have h₃ := ((hs x hx).differentiableAt (by simp)).hasFDerivAt
    have h₄ := h₃.comp_hasDerivAt 0 h₂
    exact h₁.unique h₄
  intro x hx
  have hk : ContDiffAt ℂ ∞ (fun x : Coord n => ((0:ℂ),x)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have h : ContDiffAt ℂ ∞ (fun x => fderiv ℂ R (0,x) (1,0)) x :=
    (((hs x hx).fderiv_right (by simp)).comp x hk).clm_apply contDiffAt_const
  apply (h.congr_of_eventuallyEq _).contDiffWithinAt
  filter_upwards [d.openDom.mem_nhds hx] with y hy
  exact he y hy

variable (F : ℝ → Y → Y)
  (he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y, F t y = M.F (t,y))
  (ha : ∀ t u y, F (t+u) y = F t (F u y))

include he ha in
omit [MeasurableSpace Y] [IsManifold IY ∞ Y] in
private lemma translate_germ (t : ℝ) :
    ∀ᶠ s in 𝓝 t, ∀ y, F s y = M.F (↑(s-t),F t y) := by
  have lim : Tendsto (fun s : ℝ => s-t) (𝓝 t) (𝓝 0) := by
    simpa only [sub_self,id_eq] using (tendsto_id (x := 𝓝 t)).sub (tendsto_const_nhds (x := t))
  filter_upwards [lim.eventually he] with s hs y
  rw [← hs, ← ha, sub_add_cancel]

include he ha in
omit [MeasurableSpace Y] [IsManifold IY ∞ Y] in
private lemma action_continuous (hf : ∀ t, MDifferentiable IY IY (F t)) : Continuous (fun p : ℝ × Y => F p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,y⟩
  let k : ℝ × Y → ℂ × Y := fun p => (↑(p.1-t), F t p.2)
  have hk : Continuous k := (Complex.continuous_ofReal.comp
    (continuous_fst.sub continuous_const)).prodMk ((hf t).continuous.comp continuous_snd)
  have hM : ContinuousAt M.F (k (t,y)) := by
    simp only [k, sub_self, Complex.ofReal_zero]
    exact M.continuous _
  have ev : ∀ᶠ p in 𝓝 (t,y), ∀ u, F p.1 u = M.F (↑(p.1-t),F t u) :=
    (continuous_fst.tendsto (t,y)).eventually (translate_germ M F he ha t)
  exact (hM.comp hk.continuousAt).congr_of_eventuallyEq
    (ev.mono fun p hp => hp p.2)

include he ha in
private lemma action_smooth (hf : ∀ t, MDifferentiable IY IY (F t)) (c d : Patch n Y) (t : ℝ) (x : Coord n)
    (hx : x ∈ c.dom) (hd : F t (c.param x) ∈ chartSet d) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => reader d (F p.1 (c.param p.2))) (t,x) := by
  let f : Coord n → Y := F t ∘ c.param
  have h : ∀ᶠ u in 𝓝 x, MDifferentiableAt IY IY f u := by
    filter_upwards [c.openDom.mem_nhds hx] with u hu
    exact (hf t _).comp _ (c.hol _ hu)
  let k : ℝ × Coord n → ℂ × Coord n := fun p => (↑(p.1-t),p.2)
  have hk : ContDiffAt ℝ ∞ k (t,x) :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_fst.sub contDiffAt_const)).prodMk
      contDiffAt_snd
  have hm : ContDiffAt ℂ ∞ (fun p : ℂ × Coord n => reader d (M.F (p.1,f p.2))) (k (t,x)) := by
    simp only [k, sub_self, Complex.ofReal_zero]
    exact local_coordinates M d h hd
  have ev : ∀ᶠ p in 𝓝 (t,x), ∀ u, F p.1 u = M.F (↑(p.1-t),F t u) :=
    (continuous_fst.tendsto (t,x)).eventually (translate_germ M F he ha t)
  exact ((hm.restrict_scalars ℝ).comp _ hk).congr_of_eventuallyEq
    (ev.mono fun p hp => congrArg (reader d) (hp (c.param p.2)))

include he ha in
private lemma action_velocity (d : Patch n Y) (t : ℝ) (y : Y)
    (hd : F t y ∈ chartSet d) :
    HasDerivAt (fun s => reader d (F s y)) (patchField Z d (reader d (F t y))) t := by
  have ig : HasDerivAt (fun r : ℝ => (r:ℂ)) (1:ℂ) 0 := by
    change HasDerivAt Complex.ofRealCLM (1:ℂ) 0
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ)))
  have hm : HasDerivAt (fun r : ℂ => reader d (M.F (r,F t y)))
      (patchField Z d (reader d (F t y))) ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]
    exact motion_velocity M d _ hd
  have hg : HasDerivAt (fun r : ℝ => reader d (M.F (r,F t y)))
      (patchField Z d (reader d (F t y))) (t-t) := by
    simpa only [one_smul, sub_self, Function.comp_def] using hm.scomp 0 ig
  apply (hg.comp_sub_const t t).congr_of_eventuallyEq
  filter_upwards [translate_germ M F he ha t] with s hs
  exact congrArg (reader d) (hs y)

/-- A holomorphic field on a compact complex manifold integrates to a
smooth real one-parameter group of biholomorphisms. Its velocity in
each patch is the given field in those coordinates. -/
theorem compactHolomorphicFlow [CompactSpace Y] [T2Space Y] (Z : holFields (Coord n) Y) :
    ∃ F : HolFlow n Y, F.W = patchField Z := by
  obtain ⟨M⟩ := glue preferredAtlas Z
  obtain ⟨G,hg,ha,hf⟩ := real_action M
  have hz (y : Y) : G 0 y = y := by
    rw [hg.self_of_nhds, Complex.ofReal_zero, M.initial]
  let B : ℝ → Bihol n Y := fun t => {
    e := {
      toFun := G t
      invFun := G (-t)
      left_inv := fun y => by rw [← ha, neg_add_cancel, hz]
      right_inv := fun y => by rw [← ha, add_neg_cancel, hz]
      continuous_toFun := (hf t).continuous
      continuous_invFun := (hf (-t)).continuous }
    hol := hf t
    invHol := hf (-t) }
  exact ⟨⟨B,patchField Z,field_hol M,hz,ha,action_continuous M G hg ha hf,
    action_smooth M G hg ha hf,action_velocity M G hg ha⟩,rfl⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
