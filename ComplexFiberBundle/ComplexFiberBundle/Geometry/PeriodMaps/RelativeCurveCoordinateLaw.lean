import ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurveStalkDerivative

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
namespace ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve.Projection

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
  {D E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace D X] [ChartedSpace E S] {x y z : X} {f : X → S}
  (a : Projection D E f x) (b : Projection D E f y)

local instance localProductModel : ChartedSpace (E × ℂ) (E × ℂ) := chartedSpaceSelf _

theorem deriv_sub [FiniteDimensional ℂ E] {u v : X → ℂ}
    (hu : analyticGerms D x ↑u) (hv : analyticGerms D x ↑v) :
    a.deriv (u - v) =ᶠ[𝓝 x] a.deriv u - a.deriv v := by
  filter_upwards [a.tendsto_chart.eventually (a.analytic_coord hu).eventually_analyticAt,
    a.tendsto_chart.eventually (a.analytic_coord hv).eventually_analyticAt] with t ht ht'
  change fderiv ℂ ((u ∘ a.c.symm) - (v ∘ a.c.symm)) (a.c t) (0,1) = _
  rw [fderiv_sub ht.differentiableAt ht'.differentiableAt]
  rfl

theorem coord_diff (ha : z ∈ a.c.source) {v : X → ℂ}
    (hv : MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) v z) :
    DifferentiableAt ℂ (v ∘ a.c.symm) (a.c z) := by
  have hv' : MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) v (a.c.symm (a.c z)) := by
    rwa [a.c.left_inv ha]
  exact mdifferentiableAt_iff_differentiableAt.mp
    (hv'.comp _ (a.diff.mdifferentiableAt_symm (a.c.map_source ha)))

theorem vertical_diff (hb : z ∈ b.c.source) :
    MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) (fun t => (b.c t).2) z := by
  have hd : DifferentiableAt ℂ (Prod.snd : E × ℂ → ℂ) (b.c z) :=
    (ContinuousLinearMap.snd ℂ E ℂ).differentiableAt
  exact (mdifferentiableAt_iff_differentiableAt.mpr hd).comp z
    (b.diff.mdifferentiableAt hb)

private theorem slice_inv (ha : z ∈ a.c.source) :
    Tendsto (fun w => a.c.symm ((a.c z).1,w)) (𝓝 (a.c z).2) (𝓝 z) := by
  have ht : Tendsto (fun w : ℂ => ((a.c z).1,w)) (𝓝 (a.c z).2) (𝓝 (a.c z)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  simpa only [a.c.left_inv ha, Function.comp_def] using
    ((a.c.continuousAt_symm (a.c.map_source ha)).tendsto.comp ht)

/-- Holding the first coordinate fixed kills the first coordinate of
the transition derivative, even for charts centered at different points. -/
theorem transition_vertical (ha : z ∈ a.c.source) (hb : z ∈ b.c.source) :
    HasDerivAt (fun w => b.c (a.c.symm ((a.c z).1,w)))
      ((0 : E), a.deriv (fun t => (b.c t).2) z) (a.c z).2 := by
  have ht : Tendsto (fun w : ℂ => ((a.c z).1,w)) (𝓝 (a.c z).2) (𝓝 (a.c z)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have he : (fun w => (b.c (a.c.symm ((a.c z).1,w))).1) =ᶠ[𝓝 (a.c z).2]
      fun _ => (b.c z).1 := by
    filter_upwards [ht.eventually (a.c.open_target.eventually_mem (a.c.map_source ha)),
      (a.slice_inv ha).eventually (b.c.open_source.eventually_mem hb)] with w hw hw'
    have hh := a.base_inv (a.c z) (a.c.map_source ha)
    rw [a.c.left_inv ha] at hh
    rw [(b.base _ hw').2, (b.base _ hb).2, a.base_inv _ hw, hh]
  have h₁ := (hasDerivAt_const (a.c z).2 (b.c z).1).congr_of_eventuallyEq he
  have h₂ := hasDz (a.coord_diff ha (b.vertical_diff hb))
  exact h₁.prodMk h₂

theorem deriv_change_at (ha : z ∈ a.c.source) (hb : z ∈ b.c.source) {v : X → ℂ}
    (hv : MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) v z) :
    a.deriv v z = a.deriv (fun t => (b.c t).2) z * b.deriv v z := by
  let r := fun w => b.c (a.c.symm ((a.c z).1,w))
  have hr : r (a.c z).2 = b.c z := by simp only [r, Prod.mk.eta, a.c.left_inv ha]
  have h : DifferentiableAt ℂ (v ∘ b.c.symm) (r (a.c z).2) := by
    rw [hr]
    exact b.coord_diff hb hv
  have he : (fun w => v (a.c.symm ((a.c z).1,w))) =ᶠ[𝓝 (a.c z).2]
      (v ∘ b.c.symm) ∘ r := by
    filter_upwards [(a.slice_inv ha).eventually (b.c.open_source.eventually_mem hb)] with w hw
    exact congrArg v (b.c.left_inv hw).symm
  have hd := (h.hasFDerivAt.comp_hasDerivAt (a.c z).2
    (f := r) (a.transition_vertical b ha hb)).congr_of_eventuallyEq he
  have ht := (hasDz (a.coord_diff ha hv)).unique hd
  rw [hr] at ht
  refine ht.trans ?_
  have hs (u : ℂ) : ((0 : E), u) = u • ((0 : E), (1 : ℂ)) := by simp
  rw [hs, map_smul, smul_eq_mul]
  rfl

/-- Covariance of the local coefficients on an arbitrary overlap. -/
theorem deriv_change (ha : z ∈ a.c.source) (hb : z ∈ b.c.source) {v : X → ℂ}
    (hv : analyticGerms D z ↑v) :
    a.deriv v =ᶠ[𝓝 z] a.deriv (fun t => (b.c t).2) * b.deriv v := by
  filter_upwards [a.c.open_source.eventually_mem ha, b.c.open_source.eventually_mem hb,
    (analyticGerms_iff D z v).mp hv] with p hp hp' hp''
  exact a.deriv_change_at b hp hp' (hp''.mdifferentiableAt (by simp))

theorem deriv_sub_of_mem (ha : z ∈ a.c.source) {u v : X → ℂ}
    (hu : analyticGerms D z ↑u) (hv : analyticGerms D z ↑v) :
    a.deriv (u - v) =ᶠ[𝓝 z] a.deriv u - a.deriv v := by
  filter_upwards [a.c.open_source.eventually_mem ha, (analyticGerms_iff D z u).mp hu,
    (analyticGerms_iff D z v).mp hv] with t ht htu htv
  change fderiv ℂ ((u ∘ a.c.symm) - (v ∘ a.c.symm)) (a.c t) (0,1) = _
  rw [fderiv_sub (a.coord_diff ht (htu.mdifferentiableAt (by simp)))
    (a.coord_diff ht (htv.mdifferentiableAt (by simp)))]
  rfl

theorem inv_at (ha : z ∈ a.c.source) : Tendsto a.c.symm (𝓝 (a.c z)) (𝓝 z) := by
  simpa only [a.c.left_inv ha] using
    (a.c.continuousAt_symm (a.c.map_source ha)).tendsto

theorem analytic_coord_of_mem [FiniteDimensional ℂ E] (ha : z ∈ a.c.source)
    {v : X → ℂ} (hv : analyticGerms D z ↑v) : AnalyticAt ℂ (v ∘ a.c.symm) (a.c z) := by
  apply analytic_of_diff
  filter_upwards [(a.inv_at ha).eventually ((analyticGerms_iff D z v).mp hv),
    a.c.open_target.eventually_mem (a.c.map_source ha)] with q hq hq'
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((hq.mdifferentiableAt (by simp)).comp q (a.diff.mdifferentiableAt_symm hq'))

theorem pull_coord_of_mem [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 X]
    (ha : z ∈ a.c.source) {g : E × ℂ → ℂ}
    (hg : AnalyticAt ℂ g (a.c z)) : analyticGerms D z ↑(g ∘ a.c) := by
  apply germ_of_mdiff D
  filter_upwards [(a.c.continuousAt ha).eventually hg.eventually_analyticAt,
    a.c.open_source.eventually_mem ha] with y hy hy'
  exact (mdifferentiableAt_iff_differentiableAt.mpr hy.differentiableAt).comp y
    (a.diff.mdifferentiableAt hy')

theorem deriv_analytic_of_mem [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] (ha : z ∈ a.c.source) {v : X → ℂ}
    (hv : analyticGerms D z ↑v) : analyticGerms D z ↑(a.deriv v) :=
  a.pull_coord_of_mem ha (dzAnalytic (a.analytic_coord_of_mem ha hv))

theorem deriv_kernel_of_mem [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]
    (ha : z ∈ a.c.source) {v : X → ℂ} (hv : analyticGerms D z ↑v) :
    a.deriv v =ᶠ[𝓝 z] 0 ↔ v ∈ invCoeff f (analyticGerms E) (analyticCoordinates E) z := by
  have hg := a.analytic_coord_of_mem ha hv
  have hh : a.deriv v =ᶠ[𝓝 z] 0 ↔ dz (v ∘ a.c.symm) =ᶠ[𝓝 (a.c z)] 0 := by
    constructor
    · intro h
      filter_upwards [(a.inv_at ha).eventually h,
        a.c.open_target.eventually_mem (a.c.map_source ha)] with q hq hq'
      simpa only [deriv, Function.comp_apply, a.c.right_inv hq', Pi.zero_apply] using hq
    · exact fun h => h.comp_tendsto (a.c.continuousAt ha).tendsto
  rw [hh]
  let r := chartAt E (f x)
  have hr : f z ∈ r.source := (a.base z ha).1
  have hx : (a.c z).1 = r (f z) := (a.base z ha).2
  constructor
  · intro h
    obtain ⟨u, hu, he⟩ := (dz_zero_iff hg).mp h
    rw [hx] at hu
    refine ⟨u ∘ r, germ_of_mdiff E ?_, ?_⟩
    · filter_upwards [(r.continuousAt hr).eventually hu.eventually_analyticAt,
        r.open_source.eventually_mem hr] with p hp hp'
      exact (mdifferentiableAt_iff_differentiableAt.mpr hp.differentiableAt).comp p
        ((mdifferentiable_chart (I := 𝓘(ℂ,E)) (f x)).mdifferentiableAt hp')
    · filter_upwards [(a.c.continuousAt ha).eventually he,
        a.c.open_source.eventually_mem ha] with t ht ht'
      have hb' : (a.c t).1 = r (f t) := (a.base t ht').2
      simpa only [Function.comp_apply, a.c.left_inv ht', hb'] using ht
  · rintro ⟨u, _, he⟩
    have h' : v ∘ a.c.symm =ᶠ[𝓝 (a.c z)] fun q => u (r.symm q.1) := by
      filter_upwards [(a.inv_at ha).eventually he,
        a.c.open_target.eventually_mem (a.c.map_source ha)] with q hq hq'
      exact hq.trans (congrArg u (a.base_inv q hq'))
    filter_upwards [hg.eventually_analyticAt, h'.eventually_nhds] with q hq heq
    have hs : (fun w : ℂ => (v ∘ a.c.symm) (q.1,w)) =ᶠ[𝓝 q.2] fun _ => u (r.symm q.1) :=
      (show ContinuousAt (fun w : ℂ => (q.1,w)) q.2 from
        (continuous_const.prodMk continuous_id).continuousAt).eventually heq
    exact (hasDz hq.differentiableAt).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq hs)

theorem deriv_surj_of_mem [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] (ha : z ∈ a.c.source) {v : X → ℂ}
    (hv : analyticGerms D z ↑v) :
    ∃ u : X → ℂ, analyticGerms D z ↑u ∧ a.deriv u =ᶠ[𝓝 z] v := by
  let p := primitive (v ∘ a.c.symm) (a.c z)
  have hg := a.analytic_coord_of_mem ha hv
  refine ⟨p ∘ a.c, a.pull_coord_of_mem ha (primitive_analytic hg), ?_⟩
  have he : (p ∘ a.c) ∘ a.c.symm =ᶠ[𝓝 (a.c z)] p := by
    filter_upwards [a.c.open_target.eventually_mem (a.c.map_source ha)] with q hq
    simp only [Function.comp_apply, a.c.right_inv hq]
  have he' := (dz_germ he).trans (primitive_dz hg)
  filter_upwards [(a.c.continuousAt ha).eventually he', a.c.open_source.eventually_mem ha]
    with t ht ht'
  simpa only [deriv, Function.comp_apply, a.c.left_inv ht'] using ht

theorem deriv_vertical (ha : z ∈ a.c.source) :
    a.deriv (fun t => (a.c t).2) z = 1 := by
  have he : ((fun t => (a.c t).2) ∘ a.c.symm) =ᶠ[𝓝 (a.c z)] Prod.snd := by
    filter_upwards [a.c.open_target.eventually_mem (a.c.map_source ha)] with q hq
    simp only [Function.comp_apply, a.c.right_inv hq]
  have h := (dz_germ he).self_of_nhds
  refine h.trans ?_
  change (fderiv ℂ (ContinuousLinearMap.snd ℂ E ℂ) (a.c z)) (0,1) = 1
  rw [(ContinuousLinearMap.snd ℂ E ℂ).hasFDerivAt.fderiv]
  rfl

/-- The inverse vertical Jacobians multiply to one. In particular the
changes of frame for relative one-forms are nowhere zero. -/
theorem transition_mul (ha : z ∈ a.c.source) (hb : z ∈ b.c.source) :
    a.deriv (fun t => (b.c t).2) z * b.deriv (fun t => (a.c t).2) z = 1 :=
  (a.deriv_change_at b ha hb (a.vertical_diff ha)).symm.trans (a.deriv_vertical ha)

end ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve.Projection
end
