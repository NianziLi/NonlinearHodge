import NonlinearBKNMorphism.Geometry.Correspondence.BalancedMeasure
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Measure transport from the test-function definition of a volume atlas

The transfer identity on continuous functions with compact support
determines the full measure of each chart. This allows the ordinary
Jacobian rule for a map in coordinates to be used for a measurable
change of variables on the manifold.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.VolumeAtlas
open MeasureTheory Set DensityChart
open scoped Manifold Topology ENNReal

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [TopologicalSpace F] [MeasurableSpace F] [ChartedSpace V F]
    {δ : Measure F} {dV : Measure V} (C : VolumeAtlas δ dV)
    (cr : ∀ i, ContinuousOn (C.patch i).jac (C.patch i).chart.source)

include cr in
theorem continuous_integral (f : F → ℝ) (hf : Continuous f) :
    Integrable f δ ∧
    (∫ y, f y ∂δ) = ∑ a, ∫ z in tsupport (C.cutoff a),
      C.cutoff a z * (f ((C.patch a).chart.symm z) /
        (C.patch a).jac ((C.patch a).chart.symm z)) ∂dV := by
  apply C.density_integral f (fun a z =>
    f ((C.patch a).chart.symm z) / (C.patch a).jac ((C.patch a).chart.symm z))
  · intro a z hz
    let c := (C.patch a).chart
    have hy := c.map_target hz
    exact (hf.continuousAt.comp (c.symm.continuousAt hz)).div
      (((cr a).continuousAt (c.open_source.mem_nhds hy)).comp (c.symm.continuousAt hz))
      ((C.patch a).positive _ hy).ne'
  · intro a y hy
    rw [(C.patch a).chart.left_inv hy, mul_div_cancel₀ _ ((C.patch a).positive y hy).ne']

include cr in
theorem finite_of_continuous_jac : IsFiniteMeasure δ :=
  (integrable_const_iff_isFiniteMeasure one_ne_zero).mp
    (C.continuous_integral cr (fun _ => 1) continuous_const).1

variable [BorelSpace F] [CompactSpace F] [T2Space F] [SecondCountableTopology F]
    [BorelSpace V] [FiniteDimensional ℝ V] [dV.IsAddHaarMeasure] (cj : C.JacobianLaw)

include cr cj in
theorem restrict_eq_patch (a : Fin C.count) :
    δ.restrict (C.patch a).chart.source =
      Gluing.patch dV (fun i => (C.patch i).chart) (fun i => (C.patch i).jac) a := by
  let c (i) := (C.patch i).chart
  let J (i) := (C.patch i).jac
  have hd (i j y) (hi : y ∈ (c i).source) (hj : y ∈ (c j).source) :
      DifferentiableAt ℝ (c j ∘ (c i).symm) (c i y) := by
    have h : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) (c j) ((c i).symm (c i y)) := by
      rw [(c i).left_inv hi]
      exact C.chart_diff j _ hj
    exact mdifferentiableAt_iff_differentiableAt.mp
      (h.comp (c i y) (C.inverse_diff i _ ((c i).map_source hi)))
  obtain ⟨m,hm,-⟩ := Gluing.existsUnique_restrict dV c J
    (fun i => (C.patch i).positive) hd cj C.covers
  let R (i : Fin C.count) := Gluing.inverseDensity dV c J m i (hm i)
    (C.patch i).positive (cr i)
  let D : VolumeAtlas m dV :=
    { count := C.count
      dim := C.dim
      basis := C.basis
      patch := fun i => (R i).toDensityChart
      chart_diff := C.chart_diff
      inverse_diff := C.inverse_diff
      weight := C.weight
      nonneg := C.nonneg
      partition := C.partition
      subordinate := C.subordinate
      cutoff := C.cutoff
      regular := C.regular
      compact := C.compact
      inside := C.inside
      represents := C.represents }
  have eq (i : Fin C.count) : (D.patch i).jac = (C.patch i).jac := by
    change (c i).source.indicator (J i) = J i
    funext y
    by_cases hy : y ∈ (c i).source
    · exact indicator_of_mem hy _
    · exact (indicator_of_notMem hy _).trans ((C.patch i).outside y hy).symm
  have dr (i : Fin D.count) : ContinuousOn (D.patch i).jac (D.patch i).chart.source := by
    rw [eq]
    exact cr i
  have := C.finite_of_continuous_jac cr
  have := D.finite_of_continuous_jac dr
  have h : δ = m := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [(C.continuous_integral cr f f.continuous).2,
      (D.continuous_integral dr f f.continuous).2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eq]
    rfl
  exact (congrArg (fun r : Measure F => r.restrict (c a).source) h).trans (hm a)

include cr cj in
/-- The geometric chart measure of an arbitrary measurable subset. -/
theorem chart_measure (a : Fin C.count) {Y : Set F} (hy : MeasurableSet Y)
    (hi : Y ⊆ (C.patch a).chart.source) :
    δ Y = ∫⁻ z in (C.patch a).chart '' Y,
      ENNReal.ofReal ((C.patch a).jac ((C.patch a).chart.symm z))⁻¹ ∂dV := by
  have h := congrArg (fun m : Measure F => m Y) (C.restrict_eq_patch cr cj a)
  rw [Measure.restrict_apply hy, inter_eq_self_of_subset_left hi] at h
  exact h.trans (Gluing.patch_image _ _ _ _ hy hi)

omit [CompactSpace F] [T2Space F] [SecondCountableTopology F] [FiniteDimensional ℝ V]
    [dV.IsAddHaarMeasure] in
theorem measurable_chart_image (a : Fin C.count) {Y : Set F} (hy : MeasurableSet Y)
    (hi : Y ⊆ (C.patch a).chart.source) : MeasurableSet ((C.patch a).chart '' Y) := by
  classical
  let c := (C.patch a).chart
  have hm := c.symm.continuousOn.measurable_piecewise
    (continuousOn_const (c := c.symm 0)) c.open_target.measurableSet
  rw [c.image_eq_target_inter_inv_preimage hi]
  apply (c.open_target.measurableSet.inter (hy.preimage hm)).congr
  ext z
  by_cases hz : z ∈ c.target <;> simp [Set.piecewise,hz]

variable (k : F ≃ₜ F) (w : F → NNReal) (hw : Continuous w) (hp : ∀ y, 0 < (w y : ℝ))
    (hd : ∀ a b y, y ∈ (C.patch a).chart.source → k y ∈ (C.patch b).chart.source →
      DifferentiableAt ℝ ((C.patch b).chart ∘ k ∘ (C.patch a).chart.symm) ((C.patch a).chart y))
    (hj : ∀ a b y, y ∈ (C.patch a).chart.source → k y ∈ (C.patch b).chart.source →
      (w y : ℝ) * (C.patch b).jac (k y) = (C.patch a).jac y *
      |(fderiv ℝ ((C.patch b).chart ∘ k ∘ (C.patch a).chart.symm) ((C.patch a).chart y)).det|)

include cr cj hw hp hd hj

theorem chart_image_measure (a b : Fin C.count) {Y : Set F} (hy : MeasurableSet Y)
    (ha : Y ⊆ (C.patch a).chart.source) (hb : MapsTo k Y (C.patch b).chart.source) :
    δ.withDensity (fun y => w y) Y = δ (k '' Y) := by
  let c := (C.patch a).chart
  let e := (C.patch b).chart
  let f := e ∘ k ∘ c.symm
  have hi : InjOn f (c '' Y) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy',rfl⟩ h
    simp only [f, Function.comp_apply, c.left_inv (ha hx), c.left_inv (ha hy')] at h
    exact congrArg c (k.injective (e.injOn (hb hx) (hb hy') h))
  have hf : ∀ z ∈ c '' Y, HasFDerivWithinAt f (fderiv ℝ f z) (c '' Y) z := by
    rintro _ ⟨y,hyy,rfl⟩
    exact (hd a b y (ha hyy) (hb hyy)).hasFDerivAt.hasFDerivWithinAt
  have he : f '' (c '' Y) = e '' (k '' Y) := by
    rw [image_image,image_image]
    exact image_congr fun y hyy => by simp [f,c.left_inv (ha hyy)]
  have hmk : MeasurableSet (k '' Y) := k.toMeasurableEquiv.measurableEmbedding.measurableSet_image' hy
  have hm := C.measurable_chart_image a hy ha
  have hcw : Continuous (fun y => (w y : ℝ)) := NNReal.continuous_coe.comp hw
  let R : C.Reweight := ⟨_,hp,(C.continuous_integral cr _ hcw).1⟩
  have hr (i : Fin R.atlas.count) : ContinuousOn (R.atlas.patch i).jac
      (R.atlas.patch i).chart.source :=
    (cr i).div hcw.continuousOn (fun y _ => (hp y).ne')
  have hμ : δ.withDensity (fun y => w y) = R.measure := by
    change _ = δ.withDensity fun y => ENNReal.ofReal (w y : ℝ)
    simp only [ENNReal.ofReal_coe_nnreal]
  rw [hμ, R.atlas.chart_measure hr (R.jacobianLaw cj) a hy ha,
    C.chart_measure cr cj b hmk (image_subset_iff.mpr hb), ← he,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul dV hm hf hi]
  apply setLIntegral_congr_fun hm
  rintro _ ⟨y,hyy,rfl⟩
  have h₁ := (C.patch a).positive _ (ha hyy)
  have h₂ := (C.patch b).positive _ (hb hyy)
  have h₃ := hp y
  change ENNReal.ofReal ((C.patch a).jac (c.symm (c y)) / (w (c.symm (c y)) : ℝ))⁻¹ =
    ENNReal.ofReal |(fderiv ℝ f (c y)).det| * ENNReal.ofReal ((C.patch b).jac (e.symm (f (c y))))⁻¹
  have hfy : f (c y) = e (k y) := by simp [f,c.left_inv (ha hyy)]
  rw [c.left_inv (ha hyy), hfy, e.left_inv (hb hyy), ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [inv_div]
  field_simp
  exact hj a b y (ha hyy) (hb hyy)

/-- A coordinate Jacobian rule implies a change of variables of the
whole manifold measure. The test-function transfer axioms are enough. -/
theorem measurePreserving_of_chart_jacobian :
    MeasurePreserving k.toMeasurableEquiv (δ.withDensity fun y => w y) δ := by
  refine ⟨k.toMeasurableEquiv.measurable, ?_⟩
  let U (p : Fin C.count × Fin C.count) :=
    k.symm ⁻¹' (C.patch p.1).chart.source ∩ (C.patch p.2).chart.source
  have cover : ⋃ p, U p = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨a,ha⟩ := C.covers (k.symm y)
    obtain ⟨b,hb⟩ := C.covers y
    exact mem_iUnion.mpr ⟨(a,b),ha,hb⟩
  apply Measure.ext_of_iUnion_eq_univ cover
  rintro ⟨a,b⟩
  ext Y hy
  have hu : MeasurableSet (U (a,b)) :=
    ((C.patch a).chart.open_source.preimage k.symm.continuous).measurableSet.inter
      (C.patch b).chart.open_source.measurableSet
  rw [Measure.restrict_apply hy, Measure.restrict_apply hy,
    Measure.map_apply k.toMeasurableEquiv.measurable (hy.inter hu)]
  let Z := Y ∩ U (a,b)
  have hz : MeasurableSet (k ⁻¹' Z) := k.continuous.measurable (hy.inter hu)
  have ha : k ⁻¹' Z ⊆ (C.patch a).chart.source := by
    intro y h
    have h' : k.symm (k y) ∈ (C.patch a).chart.source := h.2.1
    rwa [k.symm_apply_apply] at h'
  have hb : MapsTo k (k ⁻¹' Z) (C.patch b).chart.source := fun _ h => h.2.2
  exact (C.chart_image_measure cr cj k w hw hp hd hj a b hz ha hb).trans
    (congrArg δ (image_preimage_eq Z k.surjective))

end NonlinearBKNMorphism.Bochner.VolumeAtlas
