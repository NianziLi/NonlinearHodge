import NonlinearBKNMorphism.Geometry.Correspondence.OrbitGenerator

/-!
# Real-time orbits of a compact real form

If a velocity comes from a real curve in a compact subgroup, large
powers of small increments of that curve converge to its exponential.
The closure of the real one-parameter subgroup is therefore compact.
-/

noncomputable section
open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open Filter Set
open scoped Manifold Topology

namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

variable (G : ReductiveGroup)

private theorem matrixExp_nat (w : G.Lie) (n : ℕ) :
    G.matrixExp ((n : ℝ) • w) = G.matrixExp w ^ n := by
  rw [← Complex.coe_smul, Complex.ofReal_natCast]
  induction n with
  | zero => simp [G.matrixExp_zero]
  | succ n ih =>
    rw [Nat.cast_succ, ← G.matrixExp_line w, one_smul, ih, pow_succ]

private theorem log_curve (c : ℝ → G.MatrixCarrier) (h₀ : c 0 = 1)
    (v : G.Lie) (hd : HasDerivAt (G.embed ∘ c) v.val 0) :
    HasDerivAt (G.logPatch.log ∘ G.embed ∘ c) v 0 ∧
    ∀ᶠ s in 𝓝 0, G.matrixExp (G.logPatch.log (G.embed (c s))) = c s := by
  let l := G.logPatch
  have hm : (G.embed ∘ c) 0 ∈ l.dom := by rw [Function.comp_apply, h₀]; exact l.unit
  have hr : ∀ᶠ s in 𝓝 0, G.matrixExp (l.log (G.embed (c s))) = c s :=
    (hd.continuousAt.eventually (l.dom_open.eventually_mem hm)).mono fun _ h => l.left _ h
  refine ⟨?_, hr⟩
  let f := l.log ∘ G.embed ∘ c
  have hf : DifferentiableAt ℝ f 0 :=
    ((l.analytic _ hm).differentiableAt.restrictScalars ℝ).comp 0 hd.differentiableAt
  have h : HasDerivAt (G.embed ∘ c) (deriv f 0).val 0 := by
    have e : (0 : G.Lie) = f 0 := by simp only [f, Function.comp_apply, h₀, l.log_unit]
    apply ((G.ambientLaw.exp_deriv.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq
      0 hf.hasDerivAt e).congr_of_eventuallyEq
    filter_upwards [hr] with s hs
    exact (congrArg G.embed hs.symm).trans (G.embed_exp _)
  have he : deriv f 0 = v := Subtype.ext (h.unique hd)
  exact he ▸ hf.hasDerivAt

/-- The derivative of a curve through the identity gives the power
limit `exp(t v) = lim c(t/n)^n` in the ambient matrix topology. -/
theorem real_exp_limit (v : G.Lie) (c : ℝ → G.MatrixCarrier) (h₀ : c 0 = 1)
    (hd : HasDerivAt (G.embed ∘ c) v.val 0) (t : ℝ) :
    Tendsto (fun n : ℕ => c (t * (n : ℝ)⁻¹) ^ n) atTop
      (𝓝 (G.matrixExp ((t : ℂ) • v))) := by
  obtain ⟨h, hr⟩ := G.log_curve c h₀ v hd
  let f := G.logPatch.log ∘ G.embed ∘ c
  have hf : HasDerivAt (fun s : ℝ => f (t * s)) (t • v) 0 :=
    h.scomp_of_eq 0 (by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul t) (by simp)
  have hz : f 0 = 0 := by simp only [f, Function.comp_apply, h₀, G.logPatch.log_unit]
  have hseq : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).mono_right
      (nhdsWithin_mono _ (fun _ hx => ne_of_gt hx))
  have ht : Tendsto (fun n : ℕ => (n : ℝ) • f (t * (n : ℝ)⁻¹)) atTop (𝓝 (t • v)) := by
    simpa only [Function.comp_def, zero_add, mul_zero, hz, sub_zero, inv_inv] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hf).comp hseq
  have ht₀ : Tendsto (fun n : ℕ => t * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := t)).mul (hseq.mono_right nhdsWithin_le_nhds)
  rw [Complex.coe_smul]
  apply (G.matrixExp_continuous.continuousAt.tendsto.comp ht).congr'
  filter_upwards [ht₀.eventually hr] with n hn
  rw [Function.comp_apply, G.matrixExp_nat]
  exact congrArg (· ^ n) hn

/-- Every real time exponential remains in the compact real form. -/
theorem real_exp_mem (H : Subgroup G.Points) (hk : G.CompactRealForm (H : Set G.Points))
    (v : G.Lie) (hv : G.Tangent (H : Set G.Points) v.val) (t : ℝ) :
    G.param 1 ((t : ℂ) • v) ∈ H := by
  obtain ⟨c, h₀, hm, hd⟩ := hv
  let Q : Subgroup G.MatrixCarrier := H
  have hH : IsCompact (Q : Set G.MatrixCarrier) := G.embedding.isCompact_iff.mpr hk.1
  exact hH.isClosed.mem_of_tendsto (G.real_exp_limit v c h₀ hd t)
    (Eventually.of_forall fun n => H.pow_mem (hm _) n)

/-- The real one-parameter subgroup in the matrix topology. -/
def realExp (v : G.Lie) : Multiplicative ℝ →* G.MatrixCarrier where
  toFun t := G.matrixExp ((t.toAdd : ℂ) • v)
  map_one' := by simp [G.matrixExp_zero]
  map_mul' := by
    intro s t
    rw [show (s * t).toAdd = s.toAdd + t.toAdd from rfl, Complex.ofReal_add, G.matrixExp_line]

def flowClosure (v : G.Lie) : Subgroup G.MatrixCarrier := (G.realExp v).range.topologicalClosure

theorem realExp_mem_flowClosure (v : G.Lie) (t : ℝ) :
    G.matrixExp ((t : ℂ) • v) ∈ G.flowClosure v :=
  subset_closure (show G.matrixExp ((t : ℂ) • v) ∈ (G.realExp v).range from
    ⟨Multiplicative.ofAdd t, rfl⟩)

theorem flowClosure_compact (H : Subgroup G.Points) (hk : G.CompactRealForm (H : Set G.Points))
    (v : G.Lie) (hv : G.Tangent (H : Set G.Points) v.val) :
    CompactSpace (G.flowClosure v) := by
  let Q : Subgroup G.MatrixCarrier := H
  have hH : IsCompact (Q : Set G.MatrixCarrier) := G.embedding.isCompact_iff.mpr hk.1
  have h : (G.realExp v).range ≤ Q := by
    rintro _ ⟨t,rfl⟩
    exact G.real_exp_mem H hk v hv t.toAdd
  exact isCompact_iff_compactSpace.mp (hH.of_isClosed_subset
    (G.realExp v).range.isClosed_topologicalClosure
    ((G.realExp v).range.topologicalClosure_minimal h hH.isClosed))

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K) (v : L.G.Lie)

/-- A holomorphic velocity is already determined on the real axis. -/
theorem real_axis_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {w : E} (h : HasDerivAt f w 0) :
    HasDerivAt (fun t : ℝ => f t) w 0 := by
  have hi : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hd := (h.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hi (by simp)
  change HasDerivAt (fun t : ℝ => f t) ((1 : ℂ) • w) 0 at hd
  rwa [one_smul] at hd

/-- At a zero of the generator the orbit is constant for all complex
times. One translates the initial zero velocity and works inside a chart
only for times near the origin. -/
theorem flow_fixed (p y : L.Y.carrier) (hy : y ∈ (chartAt L.Y.model p).source)
    (hz : field L v p (chartAt L.Y.model p y) = 0) (t : ℂ) :
    flow L v t y = y := by
  let e := chartAt L.Y.model p
  let f (s : ℂ) := e (flow L v s y)
  have h0 : flow L v 0 y ∈ e.source := by rw [flow_zero]; exact hy
  have hd : HasDerivAt f 0 0 := by
    have d := flow_chart_deriv L v p y 0 h0
    rw [flow_zero, hz] at d
    exact d
  have hn : ∀ᶠ s in 𝓝 (0 : ℂ), flow L v s y ∈ e.source :=
    (flow_holomorphic L v y 0).continuousAt.eventually (e.open_source.eventually_mem h0)
  have vanish (s : ℂ) (hs : flow L v s y ∈ e.source) : HasDerivAt f 0 s := by
    let a := flow L v s
    have ha : MDifferentiable 𝓘(ℂ,L.Y.model) 𝓘(ℂ,L.Y.model) a :=
      (show ComplexManifold.HolomorphicMap L.Y L.Y from
        (L.action (L.G.param 1 (s • v))).asIso.hom).holomorphic
    have he : MDifferentiableAt 𝓘(ℂ,L.Y.model) 𝓘(ℂ,L.Y.model) e (a y) :=
      (mdifferentiable_chart (I := 𝓘(ℂ,L.Y.model)) p).mdifferentiableAt hs
    have hi : MDifferentiableAt 𝓘(ℂ,L.Y.model) 𝓘(ℂ,L.Y.model) e.symm (e y) :=
      (mdifferentiable_chart (I := 𝓘(ℂ,L.Y.model)) p).symm.mdifferentiableAt (e.map_source hy)
    have h : DifferentiableAt ℂ (e ∘ a ∘ e.symm) (e y) := by
      apply mdifferentiableAt_iff_differentiableAt.mp
      apply MDifferentiableAt.comp _ _ ((ha _).comp _ hi)
      rw [Function.comp_apply, e.left_inv hy]
      exact he
    have h' := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp only [f, flow_zero])
    rw [map_zero] at h'
    have h'' : HasDerivAt (fun r => f (s + r)) 0 0 := by
      apply h'.congr_of_eventuallyEq
      filter_upwards [hn] with r hr
      simp only [Function.comp_apply, f, e.left_inv hr, flow_add, a]
    have d := HasDerivAt.comp_sub_const (f := fun r => f (s + r)) (f' := 0) s s
      (by rw [sub_self]; exact h'')
    simpa only [add_sub_cancel] using d
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  have he : ∀ᶠ s in 𝓝 (0 : ℂ), flow L v s y = y := by
    have hu : DifferentiableOn ℂ f (Metric.ball 0 r) :=
      fun s hs => (vanish s (hball hs)).differentiableAt.differentiableWithinAt
    have hv : EqOn (deriv f) 0 (Metric.ball 0 r) := fun s hs => (vanish s (hball hs)).deriv
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with s hs
    have eq := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball (0 : ℂ) r).isPreconnected hu hv hs (Metric.mem_ball_self hr)
    apply e.injOn (hball hs) hy
    simpa only [f, flow_zero] using eq
  let S := {s : ℂ | flow L v s y = y}
  have closed : IsClosed S := isClosed_eq (flow_holomorphic L v y).continuous continuous_const
  have op : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    have ht : Tendsto (fun r => r - s) (𝓝 s) (𝓝 0) := by
      simpa only [id_eq, sub_self] using (tendsto_id : Tendsto id (𝓝 s) (𝓝 s)).sub_const s
    filter_upwards [ht.eventually he] with r hr'
    change flow L v r y = y
    rw [← sub_add_cancel r s, flow_add, show flow L v s y = y from hs]
    exact hr'
  exact (show t ∈ S from (show IsClopen S from ⟨closed,op⟩).eq_univ
    ⟨0, flow_zero L v y⟩ ▸ mem_univ t)

/-- The compact orbit closure acts trivially at a zero of the field. -/
theorem flowClosure_fixed (p y : L.Y.carrier) (hy : y ∈ (chartAt L.Y.model p).source)
    (hz : field L v p (chartAt L.Y.model p y) = 0) (k : ↥(L.G.flowClosure v)) :
    L.act k.val y = y := by
  let S := {g : L.G.MatrixCarrier | L.act g y = y}
  have hc : IsClosed S := isClosed_eq
    (L.continuous_orbit_of_coord (fun g : L.G.MatrixCarrier => g) L.G.embedding.continuous y)
    continuous_const
  have h : ((L.G.realExp v).range : Set L.G.MatrixCarrier) ⊆ S := by
    rintro _ ⟨t, rfl⟩
    exact flow_fixed L v p y hy hz t.toAdd
  exact closure_minimal h hc k.property

theorem field_zero_iff_fixed (p y : L.Y.carrier) (hy : y ∈ (chartAt L.Y.model p).source) :
    field L v p (chartAt L.Y.model p y) = 0 ↔
      ∀ k : ↥(L.G.flowClosure v), L.act k.val y = y := by
  refine ⟨fun hz => flowClosure_fixed L v p y hy hz, fun h => ?_⟩
  have d := flow_chart_deriv L v p y 0 (by rw [flow_zero]; exact hy)
  rw [flow_zero] at d
  have he : (fun t : ℝ => chartAt L.Y.model p (flow L v t y)) =
      fun _ => chartAt L.Y.model p y := by
    funext t
    exact congrArg (chartAt L.Y.model p) (h ⟨_, L.G.realExp_mem_flowClosure v t⟩)
  have h' := real_axis_deriv d
  rw [he] at h'
  exact h'.unique (hasDerivAt_const _ _)

end NonlinearBKNMorphism.ProjectiveMonodromy
