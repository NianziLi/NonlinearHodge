import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.RingTheory.Complex
/-!
# Counting unramified sheets in the area formula

Example 4.15. Decompose the regular locus into countably many measurable
pieces on which the map is injective. Apply the real Jacobian theorem on
each piece and count the preimages via the disjoint partition. Critical
points contribute zero to the integral on the source.
-/

noncomputable section
open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace NonlinearBKNMorphism.DegreeChange

variable {f : ℂ → ℂ} {U : Set ℂ}

/-- The unramified part of a holomorphic affine chart. -/
def regular (f : ℂ → ℂ) (U : Set ℂ) := {x ∈ U | deriv f x ≠ 0}

theorem regular_open (ho : IsOpen U) (hf : AnalyticOnNhd ℂ f U) :
    IsOpen (regular f U) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, hd⟩
  exact inter_mem (ho.mem_nhds hx) ((hf x hx).deriv.continuousAt.eventually_ne hd)

theorem local_chart (hf : AnalyticOnNhd ℂ f U) {x} (hx : x ∈ regular f U) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, x ∈ e.source ∧ ⇑e = f :=
  ⟨_, ((hf x hx.1).hasStrictDerivAt.hasStrictFDerivAt_equiv hx.2).mem_toOpenPartialHomeomorph_source,
    rfl⟩

private theorem partition (ho : IsOpen U) (hf : AnalyticOnNhd ℂ f U) :
    ∃ s : ℕ → Set ℂ, (⋃ i, s i) = regular f U ∧ Pairwise (Function.onFun Disjoint s) ∧
      ∀ i, MeasurableSet (s i) ∧ InjOn f (s i) := by
  classical
  let R := regular f U
  have hR : IsOpen R := regular_open ho hf
  have aux (x : ℂ) : ∃ V, IsOpen V ∧ V ⊆ R ∧ InjOn f V ∧ (x ∈ R → x ∈ V) := by
    by_cases hx : x ∈ R
    · obtain ⟨e, he, rfl⟩ := local_chart hf hx
      exact ⟨e.source ∩ R, e.open_source.inter hR, inter_subset_right,
        e.injOn.mono inter_subset_left, fun _ ↦ ⟨he,hx⟩⟩
    exact ⟨∅, isOpen_empty, empty_subset _, injOn_empty _, fun h ↦ (hx h).elim⟩
  choose V hV hs hi hm using aux
  obtain ⟨t, -, ht, hc⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := V) (s := R)
    fun x hx ↦ mem_nhdsWithin_of_mem_nhds ((hV x).mem_nhds (hm x hx))
  rcases t.eq_empty_or_nonempty with rfl | hn
  · simp only [notMem_empty, iUnion_of_empty, iUnion_empty, subset_empty_iff] at hc
    exact ⟨fun _ ↦ ∅, by simpa using hc.symm, fun _ _ _ ↦ disjoint_bot_left,
      fun _ ↦ ⟨MeasurableSet.empty, injOn_empty _⟩⟩
  obtain ⟨a, rfl⟩ := ht.exists_eq_range hn
  refine ⟨disjointed (V ∘ a), ?_, disjoint_disjointed _, fun i ↦
    ⟨MeasurableSet.disjointed (f := V ∘ a) (fun j ↦ (hV (a j)).measurableSet) i,
      (hi _).mono (disjointed_subset (V ∘ a) i)⟩⟩
  rw [iUnion_disjointed]
  refine Subset.antisymm (iUnion_subset fun i ↦ hs (a i)) ?_
  intro x hx
  obtain ⟨_, ⟨i, rfl⟩, hxi⟩ := mem_iUnion₂.mp (hc hx)
  exact mem_iUnion.mpr ⟨i,hxi⟩

/-- Multiplication by the complex derivative as a map on the real tangent plane. -/
def realD (f : ℂ → ℂ) (x : ℂ) :=
  (ContinuousLinearMap.toSpanSingleton ℂ (deriv f x)).restrictScalars ℝ

theorem realD_det (f : ℂ → ℂ) (x : ℂ) : (realD f x).det = ‖deriv f x‖ ^ 2 := by
  have h : (realD f x).toLinearMap = Algebra.lmul ℝ ℂ (deriv f x) := by
    ext z
    change z * deriv f x = deriv f x * z
    exact mul_comm _ _
  change LinearMap.det (realD f x).toLinearMap = _
  rw [h, ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

/-- Each sheet containing the target value corresponds to exactly one unramified preimage. -/
private theorem count_sheets {s : ℕ → Set ℂ}
    (hu : (⋃ i, s i) = U) (hd : Pairwise (Function.onFun Disjoint s))
    (hi : ∀ i, InjOn f (s i)) (w : ℂ → ℝ≥0∞) (y : ℂ) :
    ∑' i, (f '' s i).indicator w y = (({x ∈ U | f x = y}.encard : ℕ∞) : ℝ≥0∞) * w y := by
  classical
  let T := {i | y ∈ f '' s i}
  let F := {x ∈ U | f x = y}
  have cov (x : F) : ∃ i, x.val ∈ s i := mem_iUnion.mp (hu.symm ▸ x.property.1 : x.val ∈ ⋃ i, s i)
  let a (x : F) : T := ⟨(cov x).choose, x.val, (cov x).choose_spec, x.property.2⟩
  have ha (x : F) : x.val ∈ s (a x) := (cov x).choose_spec
  have hb : Function.Bijective a := by
    constructor
    · intro x x' he
      exact Subtype.ext (hi _ (ha x) (he.symm ▸ ha x' : x'.val ∈ s (a x))
        (x.property.2.trans x'.property.2.symm))
    · rintro ⟨i, x, hx, hxy⟩
      let z : F := ⟨x, hu ▸ mem_iUnion.mpr ⟨i,hx⟩, hxy⟩
      refine ⟨z, Subtype.ext ?_⟩
      by_contra h
      exact disjoint_left.mp (hd h) (ha z) hx
  calc
    _ = ∑' i, T.indicator (fun _ ↦ w y) i := by
      apply tsum_congr
      intro i
      by_cases h : y ∈ f '' s i
      · rw [indicator_of_mem h, indicator_of_mem (show i ∈ T from h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (show i ∉ T from h)]
    _ = _ := by
      rw [← tsum_subtype, ENNReal.tsum_const, encard_congr (Equiv.ofBijective a hb)]
      rfl

/-- Area formula on an arbitrary open affine source. The multiplicity on the right
counts the unramified preimages, allowing even infinitely many sheets. -/
theorem lintegral_area (ho : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    {w : ℂ → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ x in U, ENNReal.ofReal (‖deriv f x‖ ^ 2) * w (f x) =
      ∫⁻ y, ({x ∈ regular f U | f x = y}.encard : ℝ≥0∞) * w y := by
  classical
  obtain ⟨s,hu,hd,hs⟩ := partition ho hf
  have hD (i : ℕ) (x) (hx : x ∈ s i) : HasFDerivWithinAt f (realD f x) (s i) x := by
    have hr : x ∈ regular f U := hu ▸ mem_iUnion.mpr ⟨i,hx⟩
    exact ((hf x hr.1).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hM (i : ℕ) : MeasurableSet (f '' s i) :=
    measurable_image_of_fderivWithin (hs i).1 (hD i) (hs i).2
  let g (x : ℂ) := ENNReal.ofReal (‖deriv f x‖ ^ 2) * w (f x)
  calc
    _ = ∫⁻ x in regular f U, g x := by
      rw [← lintegral_indicator ho.measurableSet, ← lintegral_indicator (regular_open ho hf).measurableSet]
      apply lintegral_congr_ae
      filter_upwards with x
      by_cases h : deriv f x = 0
      · simp [g, h, indicator]
      · simp [g, regular, h, indicator]
    _ = ∑' i, ∫⁻ x in s i, g x := hu ▸ lintegral_iUnion (fun i ↦ (hs i).1) hd g
    _ = ∑' i, ∫⁻ y, (f '' s i).indicator w y := by
      apply tsum_congr
      intro i
      rw [lintegral_indicator (hM i),
        lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hs i).1 (hD i) (hs i).2]
      simp only [realD_det, abs_of_nonneg (sq_nonneg (_ : ℝ)), g]
    _ = _ := by
      rw [← lintegral_tsum (f := fun i ↦ (f '' s i).indicator w)
        (fun i ↦ (hw.indicator (hM i)).aemeasurable)]
      exact lintegral_congr_ae (Eventually.of_forall (count_sheets hu hd (fun i ↦ (hs i).2) w))

/-- Conversion from sheet count to ordinary real area. -/
theorem integral_area (ho : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    {w : ℂ → ℝ} (hw : Continuous w) (hp : ∀ y, 0 ≤ w y)
    {d : ℕ} (hd : ∀ᵐ y ∂volume, {x ∈ regular f U | f x = y}.encard = d) :
    (∫ x in U, w (f x) * ‖deriv f x‖ ^ 2) = d * ∫ y, w y := by
  have hc : ContinuousOn (fun x ↦ w (f x) * ‖deriv f x‖ ^ 2) U :=
    fun x hx ↦ ((hw.continuousAt.comp (hf x hx).continuousAt).mul
      ((hf x hx).deriv.continuousAt.norm.pow 2)).continuousWithinAt
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦
        mul_nonneg (hp (f x)) (sq_nonneg _)) (hc.aestronglyMeasurable ho.measurableSet),
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp) hw.aestronglyMeasurable]
  let W (y : ℂ) := ENNReal.ofReal (w y)
  have hW : Measurable W := hw.measurable.ennreal_ofReal
  have h : (∫⁻ x in U, ENNReal.ofReal (w (f x) * ‖deriv f x‖ ^ 2)) = d * ∫⁻ y, W y := by
    calc
      _ = ∫⁻ x in U, ENNReal.ofReal (‖deriv f x‖ ^ 2) * W (f x) := by
        apply lintegral_congr_ae
        filter_upwards with x
        rw [mul_comm, ENNReal.ofReal_mul (sq_nonneg _)]
      _ = _ := by
        rw [lintegral_area ho hf hW, ← lintegral_const_mul _ hW]
        apply lintegral_congr_ae
        filter_upwards [hd] with y hy
        simp [hy]
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_natCast]
end NonlinearBKNMorphism.DegreeChange
