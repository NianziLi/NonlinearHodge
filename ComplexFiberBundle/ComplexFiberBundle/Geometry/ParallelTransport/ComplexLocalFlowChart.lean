import ComplexFiberBundle.Analysis.ODE.ComplexParametricPicard
import ComplexFiberBundle.Geometry.ComplexBundles.SubmersionChart

/-! # Holomorphic local horizontal coordinates for complex curve equations -/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace NonlinearHodge.PaperGeometry.ComplexODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- The local horizontal chart sends time and an initial fiber point
to time and the point reached by the ODE. -/
structure LocalFlowChart (F : ℂ × E → E) (z₀ : ℂ) (y₀ : E) (ε : ℝ) where
  chart : OpenPartialHomeomorph (ℂ × E) (ℂ × E)
  center : (z₀, y₀) ∈ chart.source
  fixes_center : chart (z₀, y₀) = (z₀, y₀)
  target_near : chart.target ⊆ ball (z₀, y₀) ε
  forward (q) : q ∈ chart.source → DifferentiableAt ℂ chart q
  backward (q) : q ∈ chart.target → DifferentiableAt ℂ chart.symm q
  projects (q) : q ∈ chart.source → (chart q).1 = q.1
  equation (q) : q ∈ chart.source →
    HasDerivAt (fun z : ℂ => (chart (z, q.2)).2) (F (chart q)) q.1

/-- The horizontal flow is a local holomorphic coordinate map. Its initial
derivative is the shear `(u, v) ↦ (u, v + u • F(z₀, y₀))`. -/
theorem exists_localFlowChart (F : ℂ × E → E) (z₀ : ℂ) (y₀ : E) {ε : ℝ}
    (hε : 0 < ε) (hf : ContDiffOn ℂ 1 F (ball (z₀, y₀) ε)) :
    Nonempty (LocalFlowChart F z₀ y₀ ε) := by
  obtain ⟨r, hr, hrle, y, hy, solve⟩ := exists_parametric_solution_near F z₀ y₀ hε hf
  let V := ball y₀ (ε / 4)
  let D := ball z₀ r ×ˢ V
  have oD : IsOpen D := isOpen_ball.prod isOpen_ball
  have y₀V : y₀ ∈ V := mem_ball_self (by positivity)
  have hz : (z₀, y₀) ∈ D := ⟨mem_ball_self hr, y₀V⟩
  let flow : ℂ × E → ℂ × E := fun p => (p.1, y p)
  have holo : DifferentiableOn ℂ flow D := differentiableOn_fst.prodMk hy
  have init (v : E) (hv : v ∈ V) : flow (z₀, v) = (z₀, v) :=
    Prod.ext rfl (solve v hv).1
  let A := fderiv ℂ flow (z₀, y₀)
  have hA : HasFDerivAt flow A (z₀, y₀) :=
    (holo.differentiableAt (oD.mem_nhds hz)).hasFDerivAt
  have tline : HasDerivAt (fun z : ℂ => (z, y₀)) (1, 0) z₀ :=
    (hasDerivAt_id z₀).prodMk (hasDerivAt_const z₀ y₀)
  have tsol : HasDerivAt (fun z : ℂ => flow (z, y₀)) (1, F (z₀, y₀)) z₀ := by
    have sol := (solve y₀ y₀V).2 z₀ (mem_ball_self hr)
    rw [(solve y₀ y₀V).1] at sol
    exact (hasDerivAt_id z₀).prodMk sol.2
  have A₁ : A (1, 0) = (1, F (z₀, y₀)) := by
    have comp : HasDerivAt (fun z : ℂ => flow (z, y₀)) (A (1, 0)) z₀ :=
      hA.comp_hasDerivAt z₀ tline
    exact comp.deriv.symm.trans tsol.deriv
  let inc := ContinuousLinearMap.inr ℂ ℂ E
  have vline : HasFDerivAt (fun v : E => (z₀, v)) inc y₀ := by
    simpa [inc] using inc.hasFDerivAt.const_add ((z₀, (0 : E)) : ℂ × E)
  have germ : flow ∘ (fun v : E => (z₀, v)) =ᶠ[𝓝 y₀] (fun v : E => (z₀, v)) :=
    (show ∀ᶠ v in 𝓝 y₀, v ∈ V from isOpen_ball.mem_nhds y₀V).mono init
  have Av : A.comp inc = inc :=
    (hA.comp y₀ vline).fderiv.symm.trans (germ.fderiv_eq.trans vline.fderiv)
  have formula (u : ℂ) (v : E) : A (u, v) = (u, v + u • F (z₀, y₀)) := by
    have sub (u v) : ((u, 0) + (0, v) : ℂ × E) = (u, v) := by simp
    have scale : u • ((1, 0) : ℂ × E) = (u, 0) := by simp [smul_eq_mul]
    have av := congrArg (fun C : E →L[ℂ] ℂ × E => C v) Av
    change A (0, v) = (0, v) at av
    rw [← sub u v, map_add, ← scale, map_smul, A₁, av]
    simp [smul_eq_mul, add_comm]
  have bij : Function.Bijective A := by
    constructor
    · intro p q h
      rcases p with ⟨u, v⟩
      rcases q with ⟨u', v'⟩
      rw [formula, formula] at h
      have hu : u = u' := congrArg Prod.fst h
      have hv := congrArg Prod.snd h
      rw [hu] at hv
      exact Prod.ext hu (add_right_cancel hv)
    · rintro ⟨u, v⟩
      exact ⟨(u, v - u • F (z₀, y₀)), by rw [formula, sub_add_cancel]⟩
  let e : (ℂ × E) ≃L[ℂ] (ℂ × E) :=
    (LinearEquiv.ofBijective A.toLinearMap bij).toContinuousLinearEquiv
  have smooth : ContDiffAt ℂ 1 flow (z₀, y₀) :=
    ((MultiComplexRegularity.differentiableOn_contDiffOn_complex oD holo).of_le
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).contDiffAt (oD.mem_nhds hz)
  obtain ⟨c, hc, eq, dc, di⟩ := Submersion.exists_biholomorphic_chart e smooth hA
  let C := c.restrOpen D oD
  have eqC : (C : ℂ × E → ℂ × E) = flow := eq
  refine ⟨⟨C, ⟨hc, hz⟩, (congrFun eqC _).trans (init y₀ y₀V), ?_,
    fun q hq => dc q hq.1, fun q hq => di q hq.1, ?_, ?_⟩⟩
  · intro q hq
    have hp := C.map_target hq
    have ret := C.right_inv hq
    let p := C.symm q
    have eqp : q = (p.1, y p) := ret.symm.trans (congrFun eqC p)
    rw [eqp, mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.mp hp.2.1).trans_le (hrle.trans (by linarith)),
      (mem_closedBall.mp ((solve p.2 hp.2.2).2 p.1 hp.2.1).1).trans_lt (by linarith)⟩
  · intro q _
    rw [congrFun eqC q]
  · intro q hq
    rw [eqC]
    exact ((solve q.2 hq.2.2).2 q.1 hq.2.1).2


omit [FiniteDimensional ℂ E] in
/-- The differential of the flow chart sends time directions to the
horizontal graph of the original equation. -/
theorem LocalFlowChart.fderiv_time {F : ℂ × E → E} {z₀ : ℂ} {y₀ : E} {ε : ℝ}
    (H : LocalFlowChart F z₀ y₀ ε) {q : ℂ × E} (hq : q ∈ H.chart.source) (u : ℂ) :
    fderiv ℂ H.chart q (u, 0) = (u, u • F (H.chart q)) := by
  let line := fun z : ℂ => (z, q.2)
  have dline : HasDerivAt line (1, 0) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have hd : DifferentiableAt ℂ H.chart (line q.1) := H.forward _ hq
  have germ : (fun z : ℂ => (H.chart (line z)).1) =ᶠ[𝓝 q.1] id :=
    (show ∀ᶠ z in 𝓝 q.1, line z ∈ H.chart.source from
      (continuous_id.prodMk continuous_const : Continuous line).continuousAt
        (H.chart.open_source.mem_nhds hq)).mono fun z hz => H.projects _ hz
  have h₁ : HasDerivAt (fun z : ℂ => (H.chart (line z)).1) 1 q.1 :=
    (hasDerivAt_id q.1).congr_of_eventuallyEq germ
  have dh : HasDerivAt (H.chart ∘ line) (1, F (H.chart q)) q.1 :=
    h₁.prodMk (H.equation _ hq)
  have h : fderiv ℂ H.chart q (1, 0) = (1, F (H.chart q)) :=
    (hd.hasFDerivAt.comp_hasDerivAt q.1 dline).deriv.symm.trans dh.deriv
  have eq : u • ((1, 0) : ℂ × E) = (u, 0) := by simp [smul_eq_mul]
  rw [← eq, map_smul, h]
  simp [smul_eq_mul]

omit [FiniteDimensional ℂ E] in
/-- In the inverse flow coordinates a horizontal vector keeps its time
component and has zero initial-value component. -/
theorem LocalFlowChart.inverse_fderiv_time {F : ℂ × E → E} {z₀ : ℂ} {y₀ : E} {ε : ℝ}
    (H : LocalFlowChart F z₀ y₀ ε) {p : ℂ × E} (hp : p ∈ H.chart.target) (u : ℂ) :
    fderiv ℂ H.chart.symm p (u, u • F p) = (u, 0) := by
  let q := H.chart.symm p
  have hq : q ∈ H.chart.source := H.chart.map_target hp
  have eq : H.chart q = p := H.chart.right_inv hp
  have germ : H.chart.symm ∘ H.chart =ᶠ[𝓝 q] id :=
    (show ∀ᶠ r in 𝓝 q, r ∈ H.chart.source from H.chart.open_source.mem_nhds hq).mono
      fun r hr => H.chart.left_inv hr
  have dback : DifferentiableAt ℂ H.chart.symm (H.chart q) := eq ▸ H.backward p hp
  have d := germ.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp q dback (H.forward _ hq), fderiv_id] at d
  have same := congrArg (fun L : (ℂ × E) →L[ℂ] (ℂ × E) => L (u, 0)) d
  change fderiv ℂ H.chart.symm (H.chart q) (fderiv ℂ H.chart q (u, 0)) = (u, 0) at same
  rw [H.fderiv_time hq, eq] at same
  exact same

end NonlinearHodge.PaperGeometry.ComplexODE
