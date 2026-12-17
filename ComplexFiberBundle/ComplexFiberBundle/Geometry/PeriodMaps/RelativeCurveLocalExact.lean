import ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurveParameterPrimitive

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open NonlinearHodge.PaperGeometry.Submersion
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
namespace ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
  {D E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace D X] [ChartedSpace E S] {x : X} {f : X → S}

theorem analytic_of_diff [FiniteDimensional ℂ D] {p : D} {v : D → ℂ}
    (hv : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ v z) : AnalyticAt ℂ v p := by
  obtain ⟨V, hV, ho, hp⟩ := mem_nhds_iff.mp hv
  exact differentiableOn_analyticOnNhd ho
    (fun z hz => (show DifferentiableAt ℂ v z from hV hz).differentiableWithinAt) p hp

theorem germ_of_mdiff (D : Type) [NormedAddCommGroup D] [NormedSpace ℂ D]
    [FiniteDimensional ℂ D] [ChartedSpace D X] [IsManifold 𝓘(ℂ,D) 1 X] {v : X → ℂ}
    (hv : ∀ᶠ z in 𝓝 x, MDifferentiableAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) v z) :
    analyticGerms D x ↑v := by
  apply (analyticGerms_iff D x v).mpr
  filter_upwards [hv.eventually_nhds] with y hy
  let c := chartAt D y
  have hm : y ∈ c.source := mem_chart_source D y
  have hh := c.map_source hm
  have ht : Tendsto c.symm (𝓝 (c y)) (𝓝 y) := by
    simpa only [c.left_inv hm] using (c.continuousAt_symm hh).tendsto
  have ha : AnalyticAt ℂ (v ∘ c.symm) (c y) := by
    apply analytic_of_diff
    filter_upwards [ht.eventually hy, c.open_target.eventually_mem hh] with z hz hz'
    apply mdifferentiableAt_iff_differentiableAt.mp
    exact hz.comp z ((mdifferentiable_chart (I := 𝓘(ℂ,D)) y).mdifferentiableAt_symm hz')
  refine contMDiffAt_iff.mpr ⟨hy.self_of_nhds.continuousAt, ?_⟩
  simpa [c, mfld_simps, contDiffWithinAt_univ] using
    (show ContDiffAt ℂ ω (v ∘ c.symm) (c y) from ha.contDiffAt)

local instance productModel : ChartedSpace (E × ℂ) (E × ℂ) := chartedSpaceSelf _

/-- A biholomorphic projection chart through x with one complex
vertical coordinate and the ordinary base chart at f x. -/
structure Projection (D E : Type) [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace D X] [ChartedSpace E S]
    (f : X → S) (x : X) where
  c : OpenPartialHomeomorph X (E × ℂ)
  mem : x ∈ c.source
  base : ∀ y ∈ c.source, f y ∈ (chartAt E (f x)).source ∧
    (c y).1 = chartAt E (f x) (f y)
  diff : c.MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,E × ℂ)

namespace Projection
variable (a : Projection D E f x)

theorem exists_chart [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 X]
    (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
    (surj : Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E) :
    Nonempty (Projection D E f x) := by
  obtain ⟨c, h, hb, hd⟩ := manifold_normal_form (V := ℂ) (hf.of_le (by simp)) x surj
    (by simpa using dim)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hd
  exact ⟨⟨c,h,hb,hd⟩⟩

theorem tendsto_inv : Tendsto a.c.symm (𝓝 (a.c x)) (𝓝 x) := by
  simpa only [a.c.left_inv a.mem] using
    (a.c.continuousAt_symm (a.c.map_source a.mem)).tendsto

theorem tendsto_chart : Tendsto a.c (𝓝 x) (𝓝 (a.c x)) :=
  (a.c.continuousAt a.mem).tendsto

theorem analytic_coord [FiniteDimensional ℂ E] {v : X → ℂ} (hv : analyticGerms D x ↑v) :
    AnalyticAt ℂ (v ∘ a.c.symm) (a.c x) := by
  apply analytic_of_diff
  filter_upwards [a.tendsto_inv.eventually ((analyticGerms_iff D x v).mp hv),
    a.c.open_target.eventually_mem (a.c.map_source a.mem)] with z hz hz'
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((hz.mdifferentiableAt (by simp)).comp z (a.diff.mdifferentiableAt_symm hz'))

theorem pull_coord [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 X] {g : E × ℂ → ℂ}
    (hg : AnalyticAt ℂ g (a.c x)) : analyticGerms D x ↑(g ∘ a.c) := by
  apply germ_of_mdiff D
  filter_upwards [a.tendsto_chart.eventually hg.eventually_analyticAt,
    a.c.open_source.eventually_mem a.mem] with y hy hy'
  exact (mdifferentiableAt_iff_differentiableAt.mpr hy.differentiableAt).comp y
    (a.diff.mdifferentiableAt hy')

/-- Coefficient of the relative differential in this vertical coordinate,
written as a function on X. Only its germ at x is used. -/
def deriv (v : X → ℂ) : X → ℂ := dz (v ∘ a.c.symm) ∘ a.c

theorem deriv_congr {u v : X → ℂ} (he : u =ᶠ[𝓝 x] v) :
    a.deriv u =ᶠ[𝓝 x] a.deriv v :=
  (dz_germ (he.comp_tendsto a.tendsto_inv)).comp_tendsto a.tendsto_chart

theorem deriv_zero_iff {v : X → ℂ} :
    a.deriv v =ᶠ[𝓝 x] 0 ↔ dz (v ∘ a.c.symm) =ᶠ[𝓝 (a.c x)] 0 := by
  constructor
  · intro h
    filter_upwards [a.tendsto_inv.eventually h,
      a.c.open_target.eventually_mem (a.c.map_source a.mem)] with q hq hq'
    simpa only [deriv, Function.comp_apply, a.c.right_inv hq', Pi.zero_apply] using hq
  · exact fun h => h.comp_tendsto a.tendsto_chart

theorem deriv_analytic [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] {v : X → ℂ} (hv : analyticGerms D x ↑v) :
    analyticGerms D x ↑(a.deriv v) :=
  a.pull_coord (dzAnalytic (a.analytic_coord hv))

theorem deriv_surj [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] {v : X → ℂ} (hv : analyticGerms D x ↑v) :
    ∃ u : X → ℂ, analyticGerms D x ↑u ∧ a.deriv u =ᶠ[𝓝 x] v := by
  let b := primitive (v ∘ a.c.symm) (a.c x)
  have hg := a.analytic_coord hv
  refine ⟨b ∘ a.c, a.pull_coord (primitive_analytic hg), ?_⟩
  have he : (b ∘ a.c) ∘ a.c.symm =ᶠ[𝓝 (a.c x)] b := by
    filter_upwards [a.c.open_target.eventually_mem (a.c.map_source a.mem)] with q hq
    simp only [Function.comp_apply, a.c.right_inv hq]
  have he' := (dz_germ he).trans (primitive_dz hg)
  filter_upwards [a.tendsto_chart.eventually he', a.c.open_source.eventually_mem a.mem]
    with z hz hz'
  simpa only [deriv, Function.comp_apply, a.c.left_inv hz'] using hz

theorem base_inv (q : E × ℂ) (hq : q ∈ a.c.target) :
    f (a.c.symm q) = (chartAt E (f x)).symm q.1 := by
  obtain ⟨h, he⟩ := a.base _ (a.c.map_target hq)
  rw [a.c.right_inv hq] at he
  rw [he, (chartAt E (f x)).left_inv h]

theorem deriv_zero_of_fiberwise [FiniteDimensional ℂ E] {v : X → ℂ}
    (hv : analyticGerms D x ↑v)
    (hc : ∀ᶠ z in 𝓝 x, ∀ᶠ y in 𝓝 z, f y = f z → v y = v z) :
    a.deriv v =ᶠ[𝓝 x] 0 := by
  apply a.deriv_zero_iff.mpr
  filter_upwards [(a.analytic_coord hv).eventually_analyticAt,
    a.tendsto_inv.eventually hc, a.c.open_target.eventually_mem (a.c.map_source a.mem)]
    with q hq hcq hm
  have ht : Tendsto (fun z : ℂ => (q.1,z)) (𝓝 q.2) (𝓝 q) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have he : (fun z : ℂ => (v ∘ a.c.symm) (q.1,z)) =ᶠ[𝓝 q.2] fun _ => v (a.c.symm q) := by
    filter_upwards [ht.eventually (a.c.open_target.eventually_mem hm),
      ((a.c.continuousAt_symm hm).tendsto.comp ht).eventually hcq] with z hz hz'
    exact hz' ((a.base_inv _ hz).trans (a.base_inv _ hm).symm)
  exact (hasDz hq.differentiableAt).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

/-- The local kernel is the inverse image of the holomorphic functions
on the base, as a predicate on representatives of actual germs on X. -/
theorem deriv_kernel [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]
    {v : X → ℂ} (hv : analyticGerms D x ↑v) :
    a.deriv v =ᶠ[𝓝 x] 0 ↔ v ∈ invCoeff f (analyticGerms E) (analyticCoordinates E) x := by
  constructor
  · intro hh
    obtain ⟨u, hu, he⟩ := (dz_zero_iff (a.analytic_coord hv)).mp (a.deriv_zero_iff.mp hh)
    let b := chartAt E (f x)
    have hb : f x ∈ b.source := mem_chart_source E _
    have hx : (a.c x).1 = b (f x) := (a.base x a.mem).2
    rw [hx] at hu
    refine ⟨u ∘ b, germ_of_mdiff E ?_, ?_⟩
    · filter_upwards [(b.continuousAt hb).eventually hu.eventually_analyticAt,
        b.open_source.eventually_mem hb] with z hz hz'
      exact (mdifferentiableAt_iff_differentiableAt.mpr hz.differentiableAt).comp z
        ((mdifferentiable_chart (I := 𝓘(ℂ,E)) (f x)).mdifferentiableAt hz')
    · filter_upwards [a.tendsto_chart.eventually he,
        a.c.open_source.eventually_mem a.mem] with y hy hy'
      have hb' : (a.c y).1 = b (f y) := (a.base y hy').2
      simpa only [Function.comp_apply, a.c.left_inv hy', hb'] using hy
  · rintro ⟨u, _, he⟩
    apply a.deriv_zero_of_fiberwise hv
    filter_upwards [he, he.eventually_nhds] with z hz hz'
    filter_upwards [hz'] with y hy h
    exact hy.trans ((congrArg u h).trans hz.symm)

end Projection

/-- A holomorphic function germ that is locally constant along each
nearby fiber descends to a holomorphic function germ on the base. -/
theorem invCoeff_of_fiberwise (D E : Type)
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {X S : Type} [TopologicalSpace X] [ChartedSpace D X] [IsManifold 𝓘(ℂ,D) 1 X]
    [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℂ,E) 1 S] {f : X → S}
    (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) {x : X}
    (surj : Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E) {v : X → ℂ}
    (hv : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ v z)
    (hc : ∀ᶠ z in 𝓝 x, ∀ᶠ y in 𝓝 z, f y = f z → v y = v z) :
    v ∈ invCoeff f (analyticGerms E) (analyticCoordinates E) x := by
  obtain ⟨a⟩ := Projection.exists_chart hf surj dim
  have hg := (analyticGerms_iff D x v).mpr hv
  exact (a.deriv_kernel hg).mp (a.deriv_zero_of_fiberwise hg hc)

end ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve
end
