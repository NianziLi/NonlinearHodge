import ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurveLocalExact

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
namespace ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve.Projection

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
  {D E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace D X] [ChartedSpace E S] {x : X} {f : X → S}
  (a : Projection D E f x)

include a in
private theorem section_germ :
    ∃ σ : S → X, Tendsto σ (𝓝 (f x)) (𝓝 x) ∧ ∀ᶠ s in 𝓝 (f x), f (σ s) = s := by
  let b := chartAt E (f x)
  have hb : f x ∈ b.source := mem_chart_source E _
  let r := fun s => (b s, (a.c x).2)
  have hr : Tendsto r (𝓝 (f x)) (𝓝 (a.c x)) := by
    have hx : b (f x) = (a.c x).1 := (a.base _ a.mem).2.symm
    simpa only [r, hx, Prod.mk.eta] using
      ((b.continuousAt hb).prodMk (continuousAt_const (y := (a.c x).2))).tendsto
  refine ⟨a.c.symm ∘ r, a.tendsto_inv.comp hr, ?_⟩
  filter_upwards [hr.eventually (a.c.open_target.eventually_mem (a.c.map_source a.mem)),
    b.open_source.eventually_mem hb] with s hs hs'
  exact (a.base_inv _ hs).trans (b.left_inv hs')

variable (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)

private theorem pull_rep {s : AnalyticStalk E (f x)} {u : S → ℂ}
    (hu : s.val = ↑u) :
    (pullStalk E D f hf x s).val = ↑(u ∘ f) := by
  change s.val.compTendsto f (hf x).continuousAt.tendsto = _
  rw [hu]
  rfl

include a in
theorem pull_injective : Function.Injective (pullStalk E D f hf x) := by
  intro u v h
  obtain ⟨g, hg, _⟩ := u.property
  obtain ⟨k, hk, _⟩ := v.property
  have e := congrArg Subtype.val h
  rw [pull_rep hf hg.symm, pull_rep hf hk.symm] at e
  obtain ⟨σ, hs, he⟩ := a.section_germ
  apply Subtype.ext
  rw [← hg, ← hk]
  apply Germ.coe_eq.mpr
  filter_upwards [hs.eventually (Germ.coe_eq.mp e), he] with s hs' hs''
  simpa only [Function.comp_apply, hs''] using hs'

private def raw (v : Germ (𝓝 x) ℂ) : Germ (𝓝 x) ℂ :=
  v.liftOn (fun g => ↑(a.deriv g)) (fun _ _ he => Germ.coe_eq.mpr (a.deriv_congr he))

variable [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 X] [FiniteDimensional ℂ E]

private def coeff (v : AnalyticStalk D x) : AnalyticStalk D x :=
  ⟨a.raw v.val, by
    obtain ⟨g, hg, hu⟩ := v.property
    rw [← hg]
    exact a.deriv_analytic (v := g) ((analyticGerms_iff D _ _).mpr hu)⟩

private theorem coeff_rep {s : AnalyticStalk D x} {v : X → ℂ} (hv : s.val = ↑v) :
    (a.coeff s).val = ↑(a.deriv v) := by
  change a.raw s.val = _
  rw [hv]
  rfl

omit [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 X] in
theorem deriv_add {u v : X → ℂ} (hu : analyticGerms D x ↑u) (hv : analyticGerms D x ↑v) :
    a.deriv (u + v) =ᶠ[𝓝 x] a.deriv u + a.deriv v := by
  filter_upwards [a.tendsto_chart.eventually (a.analytic_coord hu).eventually_analyticAt,
    a.tendsto_chart.eventually (a.analytic_coord hv).eventually_analyticAt] with y hy hy'
  change fderiv ℂ ((u ∘ a.c.symm) + (v ∘ a.c.symm)) (a.c y) (0,1) = _
  rw [fderiv_add hy.differentiableAt hy'.differentiableAt]
  rfl

omit [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 X] in
theorem deriv_mul {u v : X → ℂ} (hu : analyticGerms D x ↑u) (hv : analyticGerms D x ↑v) :
    a.deriv (u * v) =ᶠ[𝓝 x] u * a.deriv v + v * a.deriv u := by
  filter_upwards [a.tendsto_chart.eventually (a.analytic_coord hu).eventually_analyticAt,
    a.tendsto_chart.eventually (a.analytic_coord hv).eventually_analyticAt,
    a.c.open_source.eventually_mem a.mem] with y hy hy' h
  change fderiv ℂ ((u ∘ a.c.symm) * (v ∘ a.c.symm)) (a.c y) (0,1) = _
  rw [fderiv_mul hy.differentiableAt hy'.differentiableAt]
  simp only [add_apply, smul_apply, Function.comp_apply, a.c.left_inv h]
  rfl

/-- The coefficient of the relative differential on holomorphic stalks. -/
def dzMap : AnalyticStalk D x →+ AnalyticStalk D x where
  toFun := a.coeff
  map_zero' := by
    apply Subtype.ext
    rw [a.coeff_rep (s := 0) (v := fun _ => 0) rfl]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun y => by simp [deriv, dz, Function.comp_def]
  map_add' u v := by
    obtain ⟨g, hg, hg'⟩ := u.property
    obtain ⟨k, hk, hk'⟩ := v.property
    have he : (u+v).val = ↑(g+k) := by
      change u.val + v.val = _
      rw [← hg, ← hk]
      rfl
    apply Subtype.ext
    change (a.coeff (u + v)).val = (a.coeff u).val + (a.coeff v).val
    rw [a.coeff_rep he, a.coeff_rep (s := u) hg.symm, a.coeff_rep (s := v) hk.symm]
    exact Germ.coe_eq.mpr (a.deriv_add ((analyticGerms_iff D x g).mpr hg')
      ((analyticGerms_iff D x k).mpr hk'))

theorem dzMap_rep {s : AnalyticStalk D x} {v : X → ℂ} (hv : s.val = ↑v) :
    (a.dzMap s).val = ↑(a.deriv v) := a.coeff_rep hv

theorem dz_surj : Function.Surjective a.dzMap := by
  intro s
  obtain ⟨v, hv, h⟩ := s.property
  obtain ⟨u, hu, he⟩ := a.deriv_surj ((analyticGerms_iff D x v).mpr h)
  refine ⟨⟨↑u,hu⟩, Subtype.ext ?_⟩
  exact (a.dzMap_rep (s := ⟨↑u,hu⟩) (v := u) rfl).trans ((Germ.coe_eq.mpr he).trans hv)

theorem dz_mul (u v : AnalyticStalk D x) :
    a.dzMap (u*v) = u * a.dzMap v + v * a.dzMap u := by
  obtain ⟨g, hg, hg'⟩ := u.property
  obtain ⟨k, hk, hk'⟩ := v.property
  have he : (u*v).val = ↑(g*k) := by
    change u.val * v.val = _
    rw [← hg, ← hk]
    rfl
  apply Subtype.ext
  change (a.dzMap (u*v)).val = u.val * (a.dzMap v).val + v.val * (a.dzMap u).val
  rw [a.dzMap_rep he, a.dzMap_rep (s := u) hg.symm, a.dzMap_rep (s := v) hk.symm, ← hg, ← hk]
  exact Germ.coe_eq.mpr (a.deriv_mul ((analyticGerms_iff D x g).mpr hg')
    ((analyticGerms_iff D x k).mpr hk'))

variable [IsManifold 𝓘(ℂ,E) 1 S]

/-- Exactness uses the actual composition homomorphism on analytic
local rings, with no choice of representatives in its definition. -/
theorem dz_kernel :
    a.dzMap.ker = (pullStalk E D f hf x).toAddMonoidHom.range := by
  ext s
  obtain ⟨v, hv, h⟩ := s.property
  have hz : a.dzMap s = 0 ↔ a.deriv v =ᶠ[𝓝 x] 0 := by
    rw [Subtype.ext_iff, a.dzMap_rep (s := s) hv.symm]
    exact Germ.coe_eq
  rw [AddMonoidHom.mem_ker, hz, a.deriv_kernel ((analyticGerms_iff D x v).mpr h)]
  constructor
  · rintro ⟨u, hu, he⟩
    refine ⟨⟨↑u,hu⟩, Subtype.ext ?_⟩
    exact (pull_rep hf (s := ⟨↑u,hu⟩) (u := u) rfl).trans
      ((Germ.coe_eq.mpr (show v =ᶠ[𝓝 x] u ∘ f from he).symm).trans hv)
  · rintro ⟨b, hb⟩
    obtain ⟨u, hu, hh⟩ := b.property
    have e : s.val = ↑(u ∘ f) :=
      (congrArg Subtype.val hb.symm).trans (pull_rep hf (s := b) hu.symm)
    exact ⟨u, (analyticGerms_iff E _ _).mpr hh, Germ.coe_eq.mp (hv.trans e)⟩

theorem dz_base_mul (s : AnalyticStalk E (f x)) (v : AnalyticStalk D x) :
    a.dzMap (pullStalk E D f hf x s * v) = pullStalk E D f hf x s * a.dzMap v := by
  have hz : pullStalk E D f hf x s ∈ a.dzMap.ker := by
    rw [a.dz_kernel hf]
    exact ⟨s, rfl⟩
  rw [a.dz_mul, AddMonoidHom.mem_ker.mp hz, mul_zero, add_zero]

/-- In any projection chart, holomorphic functions modulo the pullbacks
of base germs identify with the holomorphic coefficients of dz. -/
def quotientEquiv :
    AnalyticStalk D x ⧸ (pullStalk E D f hf x).toAddMonoidHom.range ≃+ AnalyticStalk D x :=
  (QuotientAddGroup.quotientAddEquivOfEq (a.dz_kernel hf).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective a.dzMap a.dz_surj)

theorem quotientEquiv_apply (s : AnalyticStalk D x) :
    a.quotientEquiv hf (QuotientAddGroup.mk s) = a.dzMap s := rfl

end ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve.Projection
end
