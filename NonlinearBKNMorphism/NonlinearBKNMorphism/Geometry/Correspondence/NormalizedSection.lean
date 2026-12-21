import NonlinearBKNMorphism.Analysis.Bochner.Energy
import NonlinearBKNMorphism.Examples.Sections.Product
import NonlinearBKNMorphism.Examples.Sections.ProductCurve
import NonlinearBKNMorphism.Examples.Subfibrations.Conic
import NonlinearBKNMorphism.Geometry.Correspondence.DegreeChange
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The Fubini–Study degree of a section of the product fibration

We model the projective line as the one-point compactification of ℂ and
give it the two usual charts. The compactification controls all the sheets
near a regular value. The complement of the critical values and the image
of infinity is connected, so the degree is well defined. Applying the
area formula in the affine chart gives the result for the actual graph
pullback and its integral against Fubini–Study volume.

Open the `NonlinearBKNMorphism.DegreeChange` scope to use the manifold and
measurable instances for the sphere.
-/

noncomputable section
open Filter Topology MeasureTheory Set OnePoint
namespace NonlinearBKNMorphism.DegreeChange

/-- The Riemann sphere in the usual affine coordinate together with the point at infinity. -/
abbrev Sphere := OnePoint ℂ

def domain (F : Sphere → Sphere) := {x : ℂ | F ↑x ≠ ∞}

/-- The value at a pole is immaterial. The affine formula is integrated on `domain F`. -/
def coord (F : Sphere → Sphere) (x : ℂ) : ℂ :=
  OnePoint.rec (C := fun _ ↦ ℂ) 0 id (F ↑x)

/-- Only the holomorphy in the finite chart and continuity on the compactification
are needed to prove the sheet count. -/
structure AffineHolomorphic (F : Sphere → Sphere) : Prop where
  continuous : Continuous F
  analytic : AnalyticOnNhd ℂ (coord F) (domain F)

variable {F : Sphere → Sphere}

theorem coe_coord {x : ℂ} (hx : x ∈ domain F) : ↑(coord F x) = F ↑x := by
  obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp hx
  unfold coord
  rw [← hz]
  rfl

theorem domain_open (h : AffineHolomorphic F) : IsOpen (domain F) :=
  isClosed_singleton.isOpen_compl.preimage (h.continuous.comp OnePoint.continuous_coe)

def critical (F : Sphere → Sphere) := {x ∈ domain F | deriv (coord F) x = 0}

def exceptional (F : Sphere → Sphere) :=
  (coord F '' critical F) ∪ {y : ℂ | F ∞ = ↑y}

private theorem eq_near_of_zero {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x)
    (hz : ∀ᶠ z in 𝓝 x, deriv f z = 0) :
    ∀ᶠ z in 𝓝 x, f z = f x := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hz.and hf.eventually_analyticAt)
  filter_upwards [Metric.ball_mem_nhds x hr] with z hz
  refine (convex_ball x r).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℂ) (fun w hw ↦ (h hw).2.differentiableAt.differentiableWithinAt) ?_
    hz (Metric.mem_ball_self hr)
  intro w hw
  rw [fderivWithin_of_isOpen Metric.isOpen_ball hw,
    (h hw).2.differentiableAt.hasDerivAt.hasFDerivAt.fderiv, (h hw).1]
  simp

/-- A critical point either lies on an open constant patch, or it is isolated in
the critical locus. Both cases suffice for countability of the *values*. -/
theorem exceptional_countable (h : AffineHolomorphic F) : (exceptional F).Countable := by
  have hv (x : ℂ) (hx : x ∈ critical F) :
      {z | coord F z = coord F x} ∈ 𝓝[critical F] x := by
    have ha := h.analytic x hx.1
    rcases ha.deriv.eventually_eq_zero_or_eventually_ne_zero with h₀ | hn
    · exact mem_nhdsWithin_of_mem_nhds (eq_near_of_zero ha h₀)
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [eventually_nhdsWithin_iff.mp hn] with z hz
    intro hc
    by_cases he : z = x
    · rw [he]
    exact (hz he hc.2).elim
  obtain ⟨t,-,ht,hc⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x ↦ {z | coord F z = coord F x}) hv
  apply Countable.union
  · apply (ht.image (coord F)).mono
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,he⟩ := mem_iUnion₂.mp (hc hx)
    exact ⟨z,hz,Eq.symm he⟩
  · exact ((countable_singleton (F ∞)).preimage OnePoint.coe_injective).mono
      fun _ hy ↦ Eq.symm hy

private theorem local_homeomorph (h : AffineHolomorphic F) :
    IsLocalHomeomorphOn F (OnePoint.some '' regular (coord F) (domain F)) := by
  apply IsLocalHomeomorphOn.of_comp_right _ OnePoint.isOpenEmbedding_coe.isLocalHomeomorph.isLocalHomeomorphOn
  refine IsLocalHomeomorphOn.mk _ _ ?_
  intro x hx
  let i := OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph (OnePoint.some (X := ℂ))
  obtain ⟨e,he,hc⟩ := local_chart h.analytic hx
  refine ⟨(e.trans i).restrOpen (domain F) (domain_open h), ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source]
    exact ⟨⟨he, by simp [i, IsOpenEmbedding.toOpenPartialHomeomorph_source]⟩, hx.1⟩
  · intro z hz
    change F ↑z = ↑(e z)
    rw [hc, coe_coord hz.2]

def fiber (F : Sphere → Sphere) (y : ℂ) := F ⁻¹' {↑y}
def regFiber (F : Sphere → Sphere) (y : ℂ) :=
  {x ∈ regular (coord F) (domain F) | coord F x = y}

theorem fiber_eq {y} (hy : y ∉ exceptional F) :
    fiber F y = OnePoint.some '' regFiber F y := by
  ext z
  constructor
  · intro hz
    change F z = ↑y at hz
    obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (show z ≠ ∞ from
      fun he ↦ hy (.inr (he ▸ hz : F ∞ = ↑y)))
    have hx : x ∈ domain F := fun hh ↦ coe_ne_infty y (hz.symm.trans hh)
    have he : coord F x = y := coe_eq_coe.mp ((coe_coord hx).trans hz)
    exact ⟨x, ⟨⟨hx,fun hd ↦ hy (.inl ⟨x,⟨hx,hd⟩,he⟩)⟩,he⟩,rfl⟩
  · rintro ⟨x,⟨hx,he⟩,rfl⟩
    exact (coe_coord hx.1).symm.trans (congrArg OnePoint.some he)

theorem finite_cover (h : AffineHolomorphic F) {y} (hy : y ∉ exceptional F) :
    (fiber F y).Finite ∧ IsEvenlyCovered F ↑y (fiber F y) := by
  have hl : IsLocalHomeomorphOn F (fiber F y) := by
    rw [fiber_eq hy]
    exact (local_homeomorph h).mono (image_mono fun _ hx ↦ hx.1)
  have hi : ∀ x ∈ fiber F y, ∃ e : OpenPartialHomeomorph Sphere Sphere,
      x ∈ e.source ∧ ⇑e = F := by
    intro x hx
    obtain ⟨e,he,he'⟩ := hl x hx
    exact ⟨e,he,he'.symm⟩
  have hf : (fiber F y).Finite :=
    (isClosed_singleton.preimage h.continuous).isCompact.finite
      (.of_openPartialHomeomorph F (x := ↑y) Subset.rfl hi)
  exact ⟨hf,h.continuous.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph hf hi⟩

theorem connected_values (h : AffineHolomorphic F) :
    IsConnected (exceptional F)ᶜ := by
  apply (exceptional_countable h).isConnected_compl_of_one_lt_rank
  rw [← Module.finrank_eq_rank, Module.finrank_eq_card_basis Complex.basisOneI]
  norm_num

/-- Number of sheets over a regular value distinct from the image of infinity. -/
def degree (h : AffineHolomorphic F) : ℕ :=
  (fiber F (connected_values h).nonempty.choose).ncard

theorem degree_eq (h : AffineHolomorphic F) {y} (hy : y ∉ exceptional F) :
    degree h = (fiber F y).ncard := by
  let V := (exceptional F)ᶜ
  have : PreconnectedSpace V :=
    isPreconnected_iff_preconnectedSpace.mp (connected_values h).isPreconnected
  have hl : IsLocallyConstant (fun z : V ↦ (fiber F z).ncard) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    obtain ⟨hd,U,hz,ho,hU,H⟩ := (finite_cover h z.property).2
    have hc : Continuous (fun x : V ↦ (↑(x.val) : Sphere)) :=
      continuous_coe.comp continuous_subtype_val
    filter_upwards [hc.continuousAt.preimage_mem_nhds (ho.mem_nhds hz)] with x hx
    have he : IsEvenlyCovered F ↑(x.val) (fiber F z) := ⟨hd,U,hx,ho,hU,H⟩
    exact (ncard_congr' he.fiberHomeomorph.toEquiv).symm
  exact hl.apply_eq_of_preconnectedSpace
    ⟨(connected_values h).nonempty.choose,(connected_values h).nonempty.choose_spec⟩ ⟨y,hy⟩

theorem regular_count (h : AffineHolomorphic F) :
    ∀ᵐ y ∂volume, (regFiber F y).encard = degree h := by
  have hev : ∀ᵐ y ∂volume, y ∉ exceptional F := by
    rw [ae_iff]
    simpa using (exceptional_countable h).measure_zero volume
  filter_upwards [hev] with y hy
  rw [degree_eq h hy, (finite_cover h hy).1.cast_ncard_eq, fiber_eq hy,
    OnePoint.coe_injective.injOn.encard_image]

/-- Pullback area in affine coordinates. The critical values and the image
of infinity have already been removed from the counting argument. -/
theorem area_eq (h : AffineHolomorphic F) {w : ℂ → ℝ} (hw : Continuous w)
    (hp : ∀ y, 0 ≤ w y) :
    (∫ x in domain F, w (coord F x) * ‖deriv (coord F) x‖ ^ 2) =
      degree h * ∫ y, w y :=
  integral_area (domain_open h) h.analytic hw hp (regular_count h)

theorem degree_pos_of_regular (h : AffineHolomorphic F) {x}
    (hx : x ∈ regular (coord F) (domain F)) : 0 < degree h := by
  obtain ⟨e,he,hc⟩ := local_chart h.analytic hx
  let t := e.restrOpen (domain F) (domain_open h)
  obtain ⟨y,hy,hg⟩ := ((exceptional_countable h).dense_compl ℝ).inter_open_nonempty
    _ t.open_target ⟨_, t.map_source (show x ∈ t.source from ⟨he,hx.1⟩)⟩
  rw [degree_eq h hg, ncard_pos (finite_cover h hg).1]
  refine ⟨↑(t.symm y), ?_⟩
  change F ↑(t.symm y) = ↑y
  rw [← coe_coord (show t.symm y ∈ domain F from (t.map_target hy).2)]
  apply congrArg OnePoint.some
  rw [← hc]
  exact t.right_inv hy

theorem constant_of_zero (h : AffineHolomorphic F) (hd : degree h = 0) :
    ∃ p, ∀ z, F z = p := by
  suffices ∃ p, ∀ x : ℂ, F ↑x = p by
    obtain ⟨p,hp⟩ := this
    refine ⟨p, congrFun (OnePoint.denseRange_coe.equalizer h.continuous
      (continuous_const (y := p)) (funext hp))⟩
  rcases (domain F).eq_empty_or_nonempty with he | ⟨x,hx⟩
  · exact ⟨∞,fun z ↦ by_contra fun hz ↦ he.subset (show z ∈ domain F from hz)⟩
  let A := {z : ℂ | F ↑z = F ↑x}
  have hcl : IsClosed A :=
    isClosed_singleton.preimage (h.continuous.comp OnePoint.continuous_coe)
  have hop : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hzu : z ∈ domain F := fun h' ↦ hx ((Eq.symm hz).trans h')
    have hu := (domain_open h).mem_nhds hzu
    have hl : ∀ᶠ w in 𝓝 z, deriv (coord F) w = 0 := by
      filter_upwards [hu] with w hw
      exact by_contra fun he ↦ (degree_pos_of_regular h ⟨hw,he⟩).ne' hd
    filter_upwards [hu, eq_near_of_zero (h.analytic _ hzu) hl] with w hw he
    change F ↑w = F ↑x
    rw [← coe_coord hw, he, coe_coord hzu]
    exact hz
  have ha : A = univ := IsClopen.eq_univ ⟨hcl,hop⟩ ⟨x,rfl⟩
  exact ⟨F ↑x,fun z ↦ ha.symm.subset (mem_univ z)⟩

theorem degree_zero_iff (h : AffineHolomorphic F) : degree h = 0 ↔ ∃ p, ∀ z, F z = p := by
  refine ⟨constant_of_zero h, ?_⟩
  rintro ⟨p,hp⟩
  obtain ⟨y,hy⟩ := (connected_values h).nonempty
  rw [degree_eq h hy, ncard_eq_zero (finite_cover h hy).1]
  apply eq_empty_of_forall_notMem
  intro z hz
  exact hy (.inr (((hp ∞).trans (hp z).symm).trans hz))

open Real Measure

/-- Fubini–Study density on the affine line, with the convention of the conic example. -/
def fs (z : ℂ) : ℝ := 1 / (1 + ‖z‖^2)^2

theorem fs_pos (z : ℂ) : 0 < fs z := by unfold fs; positivity

theorem fs_continuous : Continuous fs := by
  unfold fs
  exact continuous_const.div₀ (by fun_prop) (fun _ ↦ by positivity)

theorem fs_line (z : ℂ) : Subexamples.Conic.fs z 0 1 0 = fs z := by
  simp [Subexamples.Conic.fs, fs]

/-- The two local expressions define the same FS metric on the overlap. -/
theorem fs_overlap {z : ℂ} (hz : z ≠ 0) :
    fs z⁻¹ * ‖deriv (fun t : ℂ ↦ t⁻¹) z‖ ^ 2 = fs z := by
  have h : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  change fs z⁻¹ * ‖deriv ((fun t : ℂ ↦ t)⁻¹) z‖ ^ 2 = fs z
  rw [((hasDerivAt_id' z).inv hz).deriv]
  simp only [fs, norm_inv, norm_div, norm_neg, norm_one, norm_pow]
  field_simp
  ring

private theorem radialFS :
    (∫ r in Ioi (0 : ℝ), r * (1 / (1 + r^2)^2)) = 1 / 2 := by
  let g (r : ℝ) := (-1 : ℝ) / (2 * (1 + r^2))
  have hd (r : ℝ) : HasDerivAt g (r * (1 / (1 + r^2)^2)) r := by
    have h := (hasDerivAt_const r (-1 : ℝ)).div
      ((((hasDerivAt_id' r).pow 2).const_add 1).const_mul 2) (by dsimp; positivity)
    convert h using 1
    dsimp
    field_simp
    ring
  have hl : Tendsto g atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℝ ↦ 2 * (1 + r^2)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2)
        (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide : 2 ≠ 0)))
    exact tendsto_const_nhds.div_atTop h
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (fun r _ ↦ hd r) (fun r (hr : 0 < r) ↦ by positivity) hl
  norm_num [g] at h
  simpa only [one_div] using h

theorem fs_area : (∫ z, fs z) = π := by
  calc
    _ = ∫ x in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, x.1 * (1 / (1 + x.1^2)^2) := by
      rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
      simp_rw [fs, Complex.norm_polarCoord_symm, smul_eq_mul, sq_abs]
    _ = (∫ r in Ioi (0 : ℝ), r * (1 / (1 + r^2)^2)) * ∫ _ in Ioo (-π) π, (1 : ℝ) := by
      rw [← setIntegral_prod_mul, volume_eq_prod]
      simp only [mul_one]
    _ = _ := by
      rw [radialFS, integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
        volume_real_Ioo_of_le (by linarith [pi_nonneg]), smul_eq_mul]
      ring

open Classical in
/-- Select the standard affine chart at a finite value and the reciprocal
chart at a pole. The chart is held fixed while taking the derivative. -/
def targetCoord (F : Sphere → Sphere) (x : ℂ) : ℂ → ℂ :=
  if x ∈ domain F then coord F else fun z ↦ (coord F z)⁻¹

def density (F : Sphere → Sphere) (x : ℂ) :=
  fs (targetCoord F x x) * ‖deriv (targetCoord F x) x‖ ^ 2

/-- A pole with nonzero derivative in the reciprocal chart is isolated in the
pole set. This also handles a map identically equal to infinity. -/
private theorem countable_simple_poles (F : Sphere → Sphere) :
    {x ∉ domain F | deriv (targetCoord F x) x ≠ 0}.Countable := by
  let B := {x ∉ domain F | deriv (targetCoord F x) x ≠ 0}
  have hi (x : ℂ) (hx : x ∈ B) : {x} ∈ 𝓝[B] x := by
    have hn := (differentiableAt_of_deriv_ne_zero hx.2).hasDerivAt.eventually_ne (c := 0) hx.2
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [eventually_nhdsWithin_iff.mp hn] with z hz
    intro h
    by_contra he
    have hp : F ↑z = ∞ := not_not.mp h.1
    apply hz he
    simp only [targetCoord, ite_eq_right hx.1, coord, hp]
    exact inv_zero
  obtain ⟨t,-,ht,h⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := fun x ↦ {x}) hi
  exact ht.mono (by simpa using h)

/-- Full pullback integral on the source chart, now including the points mapping to infinity. -/
theorem fs_change (h : AffineHolomorphic F) :
    (∫ x, density F x) = degree h * ∫ y, fs y := by
  rw [← area_eq h fs_continuous (fun y ↦ (fs_pos y).le),
    ← integral_indicator (domain_open h).measurableSet]
  apply integral_congr_ae
  have hev : ∀ᵐ x ∂volume, x ∉ {x ∉ domain F | deriv (targetCoord F x) x ≠ 0} := by
    rw [ae_iff]
    simpa using (countable_simple_poles F).measure_zero volume
  filter_upwards [hev] with x hx
  by_cases hu : x ∈ domain F
  · rw [indicator_of_mem hu]
    simp [density, targetCoord, hu]
  · have hz : deriv (targetCoord F x) x = 0 := by_contra fun hn ↦ hx ⟨hu,hn⟩
    rw [indicator_of_notMem hu]
    simp [density,hz]

/-- The base volume and its dual unitary frame in the affine chart. -/
def fsVolume : Measure ℂ := volume.withDensity (fun x ↦ ENNReal.ofReal (fs x))

def fsFrame (x : ℂ) : Module.Basis (Fin 1) ℂ ℂ :=
  (Module.Basis.singleton (Fin 1) ℂ).unitsSMul
    (fun _ ↦ Units.mk0 ((↑(1 + ‖x‖^2 : ℝ)) : ℂ) (by exact_mod_cast (by positivity : (1:ℝ) + ‖x‖^2 ≠ 0)))

theorem fsFrame_apply (x : ℂ) (i : Fin 1) :
    fsFrame x i = ((↑(1 + ‖x‖^2 : ℝ)) : ℂ) := by
  rw [fsFrame, Module.Basis.unitsSMul_apply, Module.Basis.singleton_apply]
  change (↑(1 + ‖x‖^2 : ℝ) : ℂ) * 1 = _
  rw [mul_one]

theorem area_complex (v : ℂ) :
    Bochner.ProductLine.area v (Complex.I * v) = ‖v‖^2 := by
  rw [Bochner.ProductLine.area_eval, Complex.sq_norm, Complex.normSq_apply]
  simp

theorem fs_unit (x : ℂ) (i : Fin 1) :
    fs x * Bochner.ProductLine.area (fsFrame x i) (Complex.I • fsFrame x i) = 1 := by
  rw [smul_eq_mul, area_complex, fsFrame_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  unfold fs
  field_simp

/-- The differential of the graph of the section in the selected chart. -/
def graphD (F : Sphere → Sphere) (x : ℂ) : ℂ →L[ℝ] ℂ × ℂ :=
  (ContinuousLinearMap.id ℝ ℂ).prod (realD (targetCoord F x) x)

theorem graph_derivative {x : ℂ} (ha : DifferentiableAt ℂ (targetCoord F x) x) :
    HasFDerivAt (fun z ↦ (z,targetCoord F x z)) (graphD F x) x :=
  (hasFDerivAt_id x).prodMk (ha.hasDerivAt.hasFDerivAt.restrictScalars ℝ)

/-- The relatively Kähler form is the pullback from the second factor. -/
def productForm (y : ℂ) : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ) →ₗ[ℝ] ℝ :=
  fs y • Bochner.ProductLine.area.compl₁₂ (LinearMap.snd ℝ ℂ ℂ) (LinearMap.snd ℝ ℂ ℂ)

def graphPull (F : Sphere → Sphere) (x : ℂ) : ℂ → ℂ → ℝ :=
  Bochner.pull (productForm (targetCoord F x x)) (graphD F x)

theorem graph_eval (F : Sphere → Sphere) (x v : ℂ) :
    graphPull F x v (Complex.I • v) = density F x * ‖v‖^2 := by
  change fs _ * Bochner.ProductLine.area (v * deriv (targetCoord F x) x)
    (Complex.I * v * deriv (targetCoord F x) x) = _
  rw [mul_assoc Complex.I, area_complex, norm_mul, mul_pow]
  unfold density
  ring

theorem graph_contraction (F : Sphere → Sphere) (x : ℂ) :
    fs x * Bochner.contraction (fsFrame x) (graphPull F x) = density F x := by
  rw [Bochner.contraction, Fin.sum_univ_one, graph_eval, mul_left_comm, ← area_complex]
  rw [show fs x * Bochner.ProductLine.area (fsFrame x 0) (Complex.I * fsFrame x 0) = 1
    from fs_unit x 0, mul_one]

theorem areaDensity_eq (F : Sphere → Sphere) (x : ℂ) :
    Examples.ProductCurve.areaDensity (targetCoord F x) (fs ∘ targetCoord F x) x =
      density F x := by
  have h : Examples.ProductCurve.derivative (targetCoord F x) x =
      fderiv ℂ (targetCoord F x) x := by
    rw [Examples.ProductCurve.derivative, mfderiv_eq_fderiv]
    rfl
  rw [Examples.ProductCurve.areaDensity, h, ← toSpanSingleton_deriv,
    ContinuousLinearMap.norm_toSpanSingleton]
  rfl

theorem bochner_integral (F : Sphere → Sphere) :
    Bochner.degree fsVolume fsFrame (graphPull F) = ∫ x, density F x := by
  rw [Bochner.degree, fsVolume, integral_withDensity_eq_integral_toReal_smul
    fs_continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (fs_pos x).le, Nat.cast_one, div_one, smul_eq_mul,
    graph_contraction]

scoped instance sphereMeasurable : MeasurableSpace Sphere := borel Sphere
scoped instance sphereBorel : BorelSpace Sphere := ⟨rfl⟩

/-- Use the affine chart to push the Fubini–Study volume to the compact sphere.
The omitted source point is null. -/
def sphereVolume : Measure Sphere := fsVolume.map OnePoint.some

theorem sphere_area : (∫ _ : Sphere, (1 : ℝ) ∂sphereVolume) = π := by
  rw [sphereVolume, OnePoint.isOpenEmbedding_coe.measurableEmbedding.integral_map,
    fsVolume, integral_withDensity_eq_integral_toReal_smul
      fs_continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (fs_pos _).le, smul_eq_mul, mul_one] using fs_area

theorem sphere_null_infty : sphereVolume {∞} = 0 := by
  rw [sphereVolume, Measure.map_apply OnePoint.continuous_coe.measurable (measurableSet_singleton _),
    OnePoint.coe_preimage_infty, measure_empty]

open scoped Manifold
local notation "J" => 𝓘(ℂ, ℂ)

def affineChart : OpenPartialHomeomorph Sphere ℂ where
  source := {∞}ᶜ
  target := univ
  toFun := OnePoint.rec (C := fun _ ↦ ℂ) 0 id
  invFun := OnePoint.some
  map_source' _ _ := mem_univ _
  map_target' x _ := coe_ne_infty x
  left_inv' z he := by
    obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.mp he
    rfl
  right_inv' _ _ := rfl
  open_source := isClosed_singleton.isOpen_compl
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro z hz
    obtain ⟨x,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hz
    apply ContinuousAt.continuousWithinAt
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_id
  continuousOn_invFun := OnePoint.continuous_coe.continuousOn

open Classical in
def switchChart : Sphere → Sphere :=
  OnePoint.rec (C := fun _ ↦ Sphere) (↑(0 : ℂ))
    (fun z ↦ if z = 0 then ∞ else ↑z⁻¹)

@[simp] theorem switch_infty : switchChart ∞ = ↑(0 : ℂ) := rfl

@[simp] theorem switch_zero : switchChart ↑(0 : ℂ) = ∞ := by
  change (if (0:ℂ) = 0 then ∞ else (↑((0:ℂ)⁻¹) : Sphere)) = ∞
  simp

theorem switch_coe {x : ℂ} (hx : x ≠ 0) : switchChart ↑x = ↑x⁻¹ := by
  change (if x = 0 then ∞ else (↑x⁻¹ : Sphere)) = _
  rw [ite_eq_right hx]

theorem switch_involutive : Function.Involutive switchChart := by
  intro z
  induction z using OnePoint.rec with
  | infty => simp
  | coe x =>
    rcases eq_or_ne x 0 with rfl | h
    · simp
    rw [switch_coe h, switch_coe (inv_ne_zero h), inv_inv]

theorem switch_continuous : Continuous switchChart := by
  rw [OnePoint.continuous_iff]
  constructor
  · rw [coclosedCompact_eq_cocompact, switch_infty]
    have h : Tendsto (Inv.inv : ℂ → ℂ) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    apply (OnePoint.continuous_coe.continuousAt.tendsto.comp h).congr'
    filter_upwards [isCompact_singleton (x := (0:ℂ)) |>.compl_mem_cocompact] with x hx
    exact (switch_coe hx).symm
  · rw [continuous_iff_continuousAt]
    intro x
    rcases eq_or_ne x 0 with rfl | h
    · have hi : Tendsto (Inv.inv : ℂ → ℂ) (𝓝[≠] 0) (coclosedCompact ℂ) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact tendsto_inv₀_nhdsNE_zero
      have ht := OnePoint.tendsto_coe_infty.comp hi
      change Tendsto (fun x : ℂ ↦ switchChart ↑x) (𝓝 0) (𝓝 (switchChart ↑(0 : ℂ)))
      rw [switch_zero]
      intro s hs
      change ∀ᶠ z : ℂ in 𝓝 0, switchChart ↑z ∈ s
      filter_upwards [eventually_nhdsWithin_iff.mp (ht hs)] with x hx
      rcases eq_or_ne x 0 with rfl | hn
      · exact switch_zero.symm ▸ mem_of_mem_nhds hs
      rw [switch_coe hn]
      exact hx hn
    · apply ContinuousAt.congr (OnePoint.continuous_coe.continuousAt.comp
        (continuousAt_inv₀ h))
      filter_upwards [eventually_ne_nhds h] with z hz
      exact (switch_coe hz).symm

def switchHomeo : Sphere ≃ₜ Sphere where
  toFun := switchChart
  invFun := switchChart
  left_inv := switch_involutive
  right_inv := switch_involutive
  continuous_toFun := switch_continuous
  continuous_invFun := switch_continuous

def inftyChart := switchHomeo.toOpenPartialHomeomorph.trans affineChart

scoped instance sphereCharts : ChartedSpace ℂ Sphere where
  atlas := {affineChart, inftyChart}
  chartAt := OnePoint.rec (C := fun _ ↦ OpenPartialHomeomorph Sphere ℂ)
    inftyChart (fun _ ↦ affineChart)
  mem_chart_source z := by
    induction z using OnePoint.rec with
    | infty => exact ⟨mem_univ _, coe_ne_infty _⟩
    | coe x => exact coe_ne_infty _
  chart_mem_atlas z := by
    induction z using OnePoint.rec with
    | infty => exact .inr rfl
    | coe x => exact .inl rfl

theorem affine_switch (z : Sphere) :
    affineChart (switchChart z) = (affineChart z)⁻¹ := by
  induction z using OnePoint.rec with
  | infty => exact (inv_zero : (0:ℂ)⁻¹ = 0).symm
  | coe x =>
    rcases eq_or_ne x 0 with rfl | h
    · rw [switch_zero]
      exact (inv_zero : (0:ℂ)⁻¹ = 0).symm
    rw [switch_coe h]
    rfl

scoped instance sphereManifold : IsManifold J 1 Sphere := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change ContDiffOn ℂ 1 (fun z ↦ e' (e.symm z))
    ((e.symm.trans e').source ∩ range (id : ℂ → ℂ))
  suffices ContDiffOn ℂ 1 (fun z ↦ e' (e.symm z)) (e.symm.trans e').source from
    this.mono inter_subset_left
  by_cases h : e = e'
  · subst e'
    exact contDiffOn_id.congr (fun z hz ↦ e.right_inv hz.1)
  have hc (s : Set ℂ) (h : ∀ z ∈ s, switchChart ↑z ≠ ∞) :
      ContDiffOn ℂ 1 (fun z : ℂ ↦ affineChart (switchChart ↑z)) s := by
    refine ((contDiffOn_inv ℂ).mono ?_).congr fun z _ ↦ affine_switch ↑z
    intro z hz
    exact fun he ↦ h z hz ((congrArg (fun x : ℂ ↦ switchChart ↑x) he).trans switch_zero)
  change e = affineChart ∨ e = inftyChart at he
  change e' = affineChart ∨ e' = inftyChart at he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact (h rfl).elim
  · exact hc _ fun _ hz ↦ hz.2.2
  · exact hc _ fun _ hz ↦ hz.2
  · exact (h rfl).elim

theorem chart_expression (F : Sphere → Sphere) (x : ℂ) :
    writtenInExtChartAt J J (↑x : Sphere) F = targetCoord F x := by
  funext z
  change chartAt ℂ (F ↑x) (F ↑z) = _
  by_cases hx : x ∈ domain F
  · obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp hx
    rw [targetCoord, ite_eq_left hx, ← hw]
    rfl
  · have he : F ↑x = ∞ := not_not.mp hx
    rw [targetCoord, ite_eq_right hx, he]
    exact affine_switch _

theorem chart_differentiable (h : MDifferentiable J J F) (x : ℂ) :
    DifferentiableAt ℂ (targetCoord F x) x := by
  have ha := ((mdifferentiableAt_iff _ _).mp (h ↑x)).2
  rw [chart_expression, modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] at ha
  exact ha

theorem affineHolomorphic_of_mdifferentiable (h : MDifferentiable J J F) :
    AffineHolomorphic F := by
  have ho : IsOpen (domain F) :=
    isClosed_singleton.isOpen_compl.preimage (h.continuous.comp OnePoint.continuous_coe)
  refine ⟨h.continuous,DifferentiableOn.analyticOnNhd ?_ ho⟩
  intro x hx
  have ha := chart_differentiable h x
  rw [targetCoord, ite_eq_left hx] at ha
  exact ha.differentiableWithinAt

theorem chart_derivative (h : MDifferentiable J J F) (x : ℂ) :
    Examples.ProductCurve.derivative F ↑x = fderiv ℂ (targetCoord F x) x := by
  rw [Examples.ProductCurve.derivative, mfderiv, ite_eq_left (h ↑x),
    chart_expression, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

def graphSection (F : Sphere → Sphere) (p : Sphere) : Sphere × Sphere := (id p, F p)

theorem graph_section (F : Sphere → Sphere) : Prod.fst ∘ graphSection F = id := rfl

theorem graph_holomorphic (h : MDifferentiable J J F) :
    MDifferentiable J (ModelWithCorners.prod J J) (graphSection F) := mdifferentiable_id.prodMk h

/-- The relative FS two-form pulled back along the graph of the holomorphic
map, evaluated in the charts at a source point and its image. -/
def spherePull (F : Sphere → Sphere) (p : Sphere) : ℂ → ℂ → ℝ :=
  Bochner.pull (productForm (chartAt ℂ (F p) (F p)))
    (fun v ↦ (v, Examples.ProductCurve.derivative F p v))

theorem spherePull_mfderiv (h : MDifferentiable J J F) (p : Sphere) :
    spherePull F p = Bochner.pull (productForm (chartAt ℂ (F p) (F p)))
      (fun v : ℂ ↦ (mfderiv J (ModelWithCorners.prod J J) (graphSection F) p v : ℂ × ℂ)) := by
  have hm := mfderiv_prodMk (mdifferentiable_id (I := J) p) (h p)
  unfold graphSection
  rw [hm, mfderiv_id]
  rfl

def sphereFrame (p : Sphere) := fsFrame (chartAt ℂ p p)

def fsRatio (F : Sphere → Sphere) (p : Sphere) :=
  fs (chartAt ℂ (F p) (F p)) / fs (chartAt ℂ p p)

def sectionDegree (F : Sphere → Sphere) := Bochner.degree sphereVolume sphereFrame (spherePull F)

theorem spherePull_coe (h : MDifferentiable J J F) (x : ℂ) :
    spherePull F ↑x = graphPull F x := by
  have hv : chartAt ℂ (F ↑x) (F ↑x) = targetCoord F x x :=
    congrFun (chart_expression F x) x
  rw [spherePull, hv, chart_derivative h, ← toSpanSingleton_deriv]
  rfl

theorem sectionDegree_eq (h : MDifferentiable J J F) :
    sectionDegree F = ∫ x, density F x := by
  rw [sectionDegree, Bochner.degree, sphereVolume,
    OnePoint.isOpenEmbedding_coe.measurableEmbedding.integral_map, ← bochner_integral F,
    Bochner.degree]
  apply integral_congr_ae
  filter_upwards with x
  rw [spherePull_coe h]
  rfl

theorem sectionDegree_eq_product (h : MDifferentiable J J F) :
    sectionDegree F = ∫ p, Examples.ProductCurve.areaDensity F (fsRatio F) p ∂sphereVolume := by
  rw [sectionDegree_eq h, sphereVolume, OnePoint.isOpenEmbedding_coe.measurableEmbedding.integral_map,
    fsVolume, integral_withDensity_eq_integral_toReal_smul
      fs_continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  have hv : chartAt ℂ (F ↑x) (F ↑x) = targetCoord F x x := congrFun (chart_expression F x) x
  rw [ENNReal.toReal_ofReal (fs_pos x).le, smul_eq_mul, Examples.ProductCurve.areaDensity,
    fsRatio, hv, chart_derivative h, ← toSpanSingleton_deriv, ContinuousLinearMap.norm_toSpanSingleton]
  change density F x = fs x * (fs (targetCoord F x x) / fs x * ‖deriv (targetCoord F x) x‖^2)
  rw [← mul_assoc, mul_div_cancel₀ _ (fs_pos x).ne']
  rfl

/-- Orthogonality to every vertical tangent vector characterizes the product connection. -/
theorem horizontal_iff (y : ℂ) (v : ℂ × ℂ) :
    (∀ w, productForm y v (0,w) = 0) ↔ v.2 = 0 := by
  constructor
  · intro h
    have he := h (Complex.I * v.2)
    change fs y * Bochner.ProductLine.area v.2 (Complex.I * v.2) = 0 at he
    rw [area_complex] at he
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (fs_pos _).ne'))
  · intro h w
    change fs y * Bochner.ProductLine.area v.2 w = 0
    simp [h]

/-- For the product connection the correction is the horizontal restriction. -/
def zeta (F : Sphere → Sphere) (p : Sphere) : ℂ → ℂ → ℝ :=
  Bochner.pull (productForm (chartAt ℂ (F p) (F p))) (fun v ↦ (v,0))

theorem zeta_zero (F : Sphere → Sphere) : zeta F = 0 := by
  funext p a b
  change fs _ * Bochner.ProductLine.area 0 0 = 0
  simp

/-- The complex-linear differential has no (0,1) part. In the holomorphic graph case
`spherePull_mfderiv` identifies it with the vertical part of the actual graph derivative. -/
theorem product_types (F : Sphere → Sphere) (p : Sphere) :
    Bochner.part10 Bochner.ProductLine.J (Examples.ProductCurve.derivative F p) =
        Examples.ProductCurve.derivative F p ∧
    Bochner.part01 Bochner.ProductLine.J (Examples.ProductCurve.derivative F p) = 0 := by
  let D := Examples.ProductCurve.derivative F p
  have hz : Bochner.part01 Bochner.ProductLine.J D = 0 := by
    funext v
    rw [Bochner.part01, D.map_smul]
    simp [Bochner.ProductLine.J_eval, smul_eq_mul, ← mul_assoc]
  refine ⟨?_,hz⟩
  funext v
  have hs := Bochner.split_parts Bochner.ProductLine.J D v
  rw [hz] at hs
  simpa using hs

def mappingDegree (h : MDifferentiable J J F) : ℕ :=
  degree (affineHolomorphic_of_mdifferentiable h)

theorem mappingDegree_eq (h : MDifferentiable J J F) {y} (hy : y ∉ exceptional F) :
    mappingDegree h = (F ⁻¹' {↑y}).ncard :=
  degree_eq (affineHolomorphic_of_mdifferentiable h) hy

/-- Example 4.15 on the two-chart sphere. The degree on the right is the number of
sheets above a regular value. No covering, finiteness, or integral formula is assumed. -/
theorem example415 (h : MDifferentiable J J F) :
    zeta F = 0 ∧
    Bochner.degree sphereVolume sphereFrame (spherePull F - zeta F) = sectionDegree F ∧
    sectionDegree F = (mappingDegree h : ℝ) * ∫ _ : Sphere, (1 : ℝ) ∂sphereVolume ∧
    sectionDegree F = (mappingDegree h : ℝ) * π ∧
    0 ≤ sectionDegree F ∧
    (sectionDegree F = 0 ↔ ∃ q, ∀ p, F p = q) ∧
    (sectionDegree F = 0 ↔ Examples.ProductCurve.FlatSection F) := by
  have ha := affineHolomorphic_of_mdifferentiable h
  have hw : sectionDegree F = (mappingDegree h : ℝ) * π := by
    rw [sectionDegree_eq h, fs_change ha, fs_area]
    rfl
  have hz : sectionDegree F = 0 ↔ ∃ q, ∀ p, F p = q := by
    rw [hw, mul_eq_zero, or_iff_left Real.pi_ne_zero, Nat.cast_eq_zero]
    exact degree_zero_iff ha
  refine ⟨zeta_zero F, ?_, ?_, hw, ?_, hz,
    hz.trans (Examples.ProductCurve.flat_iff_constant h).symm⟩
  · rw [zeta_zero, sub_zero]
    rfl
  · rw [sphere_area,hw]
  · rw [hw]
    positivity

/-- Integrability is automatic, including for constant maps. -/
theorem section_integrable (h : MDifferentiable J J F) :
    Integrable (fun p ↦ Bochner.contraction (sphereFrame p) (spherePull F p) / (1 : ℝ))
      sphereVolume := by
  by_cases hz : sectionDegree F = 0
  · have hf : Examples.ProductCurve.FlatSection F := (example415 h).2.2.2.2.2.2.mp hz
    have he (p : Sphere) : Examples.ProductCurve.derivative F p = 0 := hf p
    have hp (p : Sphere) : spherePull F p = 0 := by
      unfold spherePull
      rw [he]
      funext a b
      change fs _ * Bochner.ProductLine.area 0 0 = 0
      simp
    simp [hp, Bochner.contraction]
  · apply Integrable.of_integral_ne_zero
    simpa only [sectionDegree, Bochner.degree, Nat.cast_one] using hz

end NonlinearBKNMorphism.DegreeChange
