import NonlinearBKNMorphism.Geometry.Correspondence.HyperplaneSections

/-!
# The embedding from all hyperplane sections

Choosing a basis of sections gives new homogeneous coordinates.  The old
coordinates are fixed linear combinations of them.  In normalized affine
charts this projection is holomorphic wherever the old denominator is
nonzero, so injectivity of the original differential implies injectivity
for the full system.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open LinearSlice
open scoped Manifold Topology InnerProductSpace
open Filter Set

namespace NonlinearBKNMorphism.ProjectiveMonodromy.Coordinates

universe u
variable {Y : ComplexManifold.{u}} {I J : Type} [Fintype I] [Fintype J]
    (c : Coordinates Y I) (b : Module.Basis J ℂ c.sections)

private def systemLift (y : Y.carrier) : V J :=
  WithLp.toLp 2 fun j => (b j).val y

/-- Linear projection to the original coordinates, by expanding the
coordinate sections in the chosen basis. -/
def completeProjection : V J →L[ℂ] V I :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      ∑ j, b.repr ⟨fun y => c.lift y i,c.coordinate_mem i⟩ j •
        (EuclideanSpace.proj j : V J →L[ℂ] ℂ))

private theorem projection_system (y : Y.carrier) :
    c.completeProjection b (c.systemLift b y) = c.lift y := by
  ext i
  let s : c.sections := ⟨fun y => c.lift y i,c.coordinate_mem i⟩
  let ev : c.sections →ₗ[ℂ] ℂ :=
    { toFun := fun f => f.val y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he := congrArg ev (b.sum_repr s)
  simp only [map_sum,map_smul] at he
  change (∑ j, b.repr s j • (EuclideanSpace.proj j : V J →L[ℂ] ℂ))
    (c.systemLift b y) = c.lift y i
  rw [sum_apply]
  exact he

private theorem system_nonzero (y : Y.carrier) : c.systemLift b y ≠ 0 := by
  intro h
  apply c.nonzero y
  rw [← c.projection_system b,h,map_zero]

private theorem system_separates (y z : Y.carrier) (a : ℂ)
    (h : c.systemLift b y = a • c.systemLift b z) : y = z := by
  apply c.separates y z a
  rw [← c.projection_system b y, ← c.projection_system b z, h, map_smul]

private theorem scale_normalized {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (U : A →L[ℂ] ℂ) {a : ℂ} (ha : a ≠ 0) (w : A) :
    (U (a • w))⁻¹ • (a • w) = (U w)⁻¹ • w := by
  rw [map_smul,smul_eq_mul,mul_inv_rev,← mul_smul,mul_assoc,inv_mul_cancel₀ ha,mul_one]

private theorem near_old_chart (y : Y.carrier) (U : V I →L[ℂ] ℂ)
    (hu : U (c.lift y) ≠ 0) :
    ∀ᶠ t in 𝓝 (chartAt Y.model y y), U (c.lift ((chartAt Y.model y).symm t)) ≠ 0 := by
  let e := chartAt Y.model y
  let w := normalizedChartLift Y.model c.lift U y
  have hy : y ∈ e.source := mem_chart_source _ _
  have h₀ : U (w (e y)) ≠ 0 := by
    change U ((U (c.lift (e.symm (e y))))⁻¹ • c.lift (e.symm (e y))) ≠ 0
    rw [e.left_inv hy,map_smul,smul_eq_mul,inv_mul_cancel₀ hu]
    exact one_ne_zero
  have hc : ContinuousAt (fun t => U (w t)) (e y) :=
    U.continuous.continuousAt.comp (c.analytic y U hu).continuousAt
  filter_upwards [hc.eventually_ne h₀] with t ht
  intro hz
  apply ht
  change U ((U (c.lift (e.symm t)))⁻¹ • c.lift (e.symm t)) = 0
  rw [hz,inv_zero,zero_smul,map_zero]

private theorem chart_section_analytic (s : c.sections) (y : Y.carrier)
    (U : V I →L[ℂ] ℂ) (hu : U (c.lift y) ≠ 0) :
    AnalyticAt ℂ ((fun x => s.val x / U (c.lift x)) ∘ (chartAt Y.model y).symm)
      (chartAt Y.model y y) := by
  let e := chartAt Y.model y
  have hy : e y ∈ e.target := e.map_source (mem_chart_source _ _)
  obtain ⟨W,hw,ho,hy'⟩ := mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds hy) (c.near_old_chart y U hu))
  refine MultiComplexRegularity.differentiableOn_analyticOnNhd ho ?_ _ hy'
  intro t ht
  have h := hw ht
  have he : MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) e.symm t :=
    (mdifferentiable_chart (I := 𝓘(ℂ,Y.model)) y).symm.mdifferentiableAt h.1
  exact (mdifferentiableAt_iff_differentiableAt.mp
    ((c.section_diff s.property (e.symm t) U h.2).comp t he)).differentiableWithinAt

private theorem system_analytic (y : Y.carrier) (W : V J →L[ℂ] ℂ)
    (hw : W (c.systemLift b y) ≠ 0) :
    AnalyticAt ℂ (normalizedChartLift Y.model (c.systemLift b) W y)
      (chartAt Y.model y y) := by
  let e := chartAt Y.model y
  let U := innerSL ℂ (c.lift y)
  have hu : U (c.lift y) ≠ 0 := inner_self_ne_zero.mpr (c.nonzero y)
  let q := fun t => (U (c.lift (e.symm t)))⁻¹ • c.systemLift b (e.symm t)
  have hq : AnalyticAt ℂ q (e y) := by
    let p := PiLp.continuousLinearEquiv 2 ℂ (fun _ : J => ℂ)
    have he : AnalyticAt ℂ (fun t j => (b j).val (e.symm t) / U (c.lift (e.symm t))) (e y) := by
      apply AnalyticAt.pi (Fm := fun _ : J => ℂ)
        (f := fun j t => (b j).val (e.symm t) / U (c.lift (e.symm t)))
      intro j
      exact c.chart_section_analytic (b j) y U hu
    apply ((p.symm.toContinuousLinearMap.analyticAt _).comp he).congr
    filter_upwards with t
    ext j
    change (b j).val (e.symm t) / U (c.lift (e.symm t)) =
      (U (c.lift (e.symm t)))⁻¹ * (b j).val (e.symm t)
    rw [div_eq_mul_inv,mul_comm]
  have hn : W (q (e y)) ≠ 0 := by
    have hy : y ∈ e.source := mem_chart_source _ _
    dsimp only [q]
    rw [e.left_inv hy,map_smul,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hu) hw
  apply ((((W.analyticAt _).comp hq).inv hn).smul hq).congr
  filter_upwards [c.near_old_chart y U hu] with t ht
  exact scale_normalized W (inv_ne_zero ht) _

private theorem system_immersion (y : Y.carrier) (W : V J →L[ℂ] ℂ)
    (hw : W (c.systemLift b y) ≠ 0) :
    Function.Injective (fderiv ℂ (normalizedChartLift Y.model (c.systemLift b) W y)
      (chartAt Y.model y y)) := by
  let e := chartAt Y.model y
  let z := e y
  let U := innerSL ℂ (c.lift y)
  have hu : U (c.lift y) ≠ 0 := inner_self_ne_zero.mpr (c.nonzero y)
  let P := c.completeProjection b
  let f := normalizedChartLift Y.model (c.systemLift b) W y
  let g := fun s => (U (P s))⁻¹ • P s
  let a := fun x => (W (c.systemLift b x))⁻¹
  have hr (t) : P (f t) = a (e.symm t) • c.lift (e.symm t) := by
    change c.completeProjection b (a (e.symm t) • c.systemLift b (e.symm t)) = _
    rw [map_smul,c.projection_system]
  have ha : U (P (f z)) ≠ 0 := by
    have hy : y ∈ e.source := mem_chart_source _ _
    rw [hr,show z = e y from rfl,e.left_inv hy,map_smul,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hw) hu
  have hf : AnalyticAt ℂ f z := c.system_analytic b y W hw
  have hg : AnalyticAt ℂ g (f z) :=
    (((U.comp P).analyticAt _).inv ha).smul (P.analyticAt _)
  have hc : ContinuousAt (fun t => U (P (f t))) z :=
    (U.comp P).continuous.continuousAt.comp hf.continuousAt
  have he : (g ∘ f) =ᶠ[𝓝 z] normalizedChartLift Y.model c.lift U y := by
    filter_upwards [hc.eventually_ne ha] with t ht
    have ht' : a (e.symm t) ≠ 0 := by
      intro hz
      apply ht
      rw [hr,hz,zero_smul,map_zero]
    change (U (P (f t)))⁻¹ • P (f t) = _
    rw [hr]
    exact scale_normalized U ht' _
  have hi := c.immersion y U hu
  change Function.Injective (fderiv ℂ (normalizedChartLift Y.model c.lift U y) z) at hi
  rw [← he.fderiv_eq,fderiv_comp _ hg.differentiableAt hf.differentiableAt] at hi
  exact fun v w h => hi (congrArg (fderiv ℂ g (f z)) h)

/-- The complete linear system is an embedding for every choice of basis. -/
def completeEmbedding : Coordinates Y J where
  lift := c.systemLift b
  nonzero := c.system_nonzero b
  separates := c.system_separates b
  analytic := c.system_analytic b
  immersion := c.system_immersion b

theorem completeEmbedding_lift (y : Y.carrier) (j : J) :
    (c.completeEmbedding b).lift y j = (b j).val y := rfl

theorem completeProjection_lift (y : Y.carrier) :
    c.completeProjection b ((c.completeEmbedding b).lift y) = c.lift y :=
  c.projection_system b y

end NonlinearBKNMorphism.ProjectiveMonodromy.Coordinates
