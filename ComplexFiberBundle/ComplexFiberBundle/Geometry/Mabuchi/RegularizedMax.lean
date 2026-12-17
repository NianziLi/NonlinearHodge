import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Filter Set Topology MeasureTheory
open scoped ContDiff
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- A smooth nondecreasing slope with a symmetric transition interval. -/
def chiSlope (δ t : ℝ) := Real.smoothTransition ((δ + t) / (2 * δ))

/-- The smooth convex positive part, normalized to agree with the positive
part on both complementary half lines. -/
def chi (δ t : ℝ) := ∫ s in -δ..t, chiSlope δ s

def smoothMax (δ x y : ℝ) := x + chi δ (y - x)

variable {δ : ℝ}

lemma chiSlope_smooth (δ : ℝ) : ContDiff ℝ ∞ (chiSlope δ) := by
  apply Real.smoothTransition.contDiff.comp
  exact (contDiff_const.add contDiff_id).div_const _

lemma chi_hasDerivAt (δ t : ℝ) : HasDerivAt (chi δ) (chiSlope δ t) t := by
  have h := (chiSlope_smooth δ).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

lemma chi_deriv (δ : ℝ) : deriv (chi δ) = chiSlope δ :=
  funext fun t => (chi_hasDerivAt δ t).deriv

lemma chi_smooth (δ : ℝ) : ContDiff ℝ ∞ (chi δ) := by
  have h : ContDiff ℝ (∞ + 1) (chi δ) := by
    rw [contDiff_succ_iff_deriv,chi_deriv]
    exact ⟨fun t => (chi_hasDerivAt δ t).differentiableAt, by simp, chiSlope_smooth δ⟩
  simpa using h

lemma chi_deriv_mem (δ t : ℝ) : deriv (chi δ) t ∈ Icc (0 : ℝ) 1 := by
  rw [chi_deriv]
  exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

lemma chi_deriv_mono (hδ : 0 < δ) : Monotone (deriv (chi δ)) := by
  rw [chi_deriv]
  intro x y hxy
  exact Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by positivity))

lemma chi_second_nonneg (hδ : 0 < δ) (t : ℝ) : 0 ≤ deriv (deriv (chi δ)) t :=
  (chi_deriv_mono hδ).deriv_nonneg

lemma chi_convex (hδ : 0 < δ) : ConvexOn ℝ univ (chi δ) :=
  MonotoneOn.convexOn_of_deriv convex_univ (chi_smooth δ).continuous.continuousOn
    ((chi_smooth δ).differentiable (by simp)).differentiableOn ((chi_deriv_mono hδ).monotoneOn _)

lemma chi_mono (δ : ℝ) : Monotone (chi δ) :=
  monotone_of_deriv_nonneg ((chi_smooth δ).differentiable (by simp))
    fun t => (chi_deriv_mem δ t).1

lemma chi_zero (hδ : 0 < δ) {t : ℝ} (ht : t ≤ -δ) : chi δ t = 0 := by
  unfold chi
  refine Eq.trans (intervalIntegral.integral_congr ?_) intervalIntegral.integral_zero
  intro s hs
  rw [uIcc_of_ge ht] at hs
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) (by positivity))

lemma chi_symm (hδ : 0 < δ) (t : ℝ) : chi δ t = t + chi δ (-t) := by
  let F := fun s => chi δ s - (s + chi δ (-s))
  have h (s : ℝ) : HasDerivAt F 0 s := by
    have hh := (chi_hasDerivAt δ s).sub
      ((hasDerivAt_id' s).add ((chi_hasDerivAt δ (-s)).comp s (hasDerivAt_neg s)))
    have hsum : chiSlope δ s + chiSlope δ (-s) = 1 := by
      let r := (δ + s) / (2 * δ)
      have hr : (δ + -s) / (2 * δ) = 1 - r := by
        unfold r
        field_simp
        ring
      unfold chiSlope
      rw [hr]
      change Real.smoothTransition r + Real.smoothTransition (1 - r) = 1
      unfold Real.smoothTransition
      rw [sub_sub_cancel, add_comm (expNegInvGlue (1 - r)),← add_div,
        div_self (Real.smoothTransition.pos_denom r).ne']
    rw [show chiSlope δ s - (1 + chiSlope δ (-s) * -1) = 0 by linarith] at hh
    exact hh
  have he := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0
  have hz : F 0 = 0 := by simp [F]
  exact sub_eq_zero.mp (he.trans hz)

lemma chi_id (hδ : 0 < δ) {t : ℝ} (ht : δ ≤ t) : chi δ t = t := by
  rw [chi_symm hδ t, chi_zero hδ (neg_le_neg ht),add_zero]

lemma chi_bound (hδ : 0 < δ) (t : ℝ) :
    max 0 t ≤ chi δ t ∧ chi δ t ≤ max 0 t + δ := by
  have hn (s : ℝ) : 0 ≤ chi δ s := by
    rcases le_total s (-δ) with h | h
    · exact (chi_zero hδ h).ge
    · exact (chi_zero hδ le_rfl).symm.le.trans (chi_mono δ h)
  have hu (s : ℝ) (hs : s ≤ 0) : chi δ s ≤ δ :=
    (chi_mono δ (hs.trans hδ.le)).trans (chi_id hδ le_rfl).le
  rcases le_total t 0 with h | h
  · rw [max_eq_left h,zero_add]
    exact ⟨hn _,hu _ h⟩
  · rw [max_eq_right h,chi_symm hδ t]
    exact ⟨le_add_of_nonneg_right (hn _), add_le_add le_rfl (hu _ (neg_nonpos.mpr h))⟩

lemma smoothMax_smooth (δ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => smoothMax δ p.1 p.2) :=
  contDiff_fst.add ((chi_smooth δ).comp (contDiff_snd.sub contDiff_fst))

lemma smoothMax_left (hδ : 0 < δ) {x y : ℝ} (h : y + δ ≤ x) :
    smoothMax δ x y = x := by
  unfold smoothMax
  rw [chi_zero hδ (show y - x ≤ -δ by linarith),add_zero]

lemma smoothMax_right (hδ : 0 < δ) {x y : ℝ} (h : x + δ ≤ y) :
    smoothMax δ x y = y := by
  unfold smoothMax
  rw [chi_id hδ (show δ ≤ y - x by linarith)]
  ring

lemma smoothMax_comm (hδ : 0 < δ) (x y : ℝ) : smoothMax δ x y = smoothMax δ y x := by
  unfold smoothMax
  rw [chi_symm hδ (y-x),neg_sub]
  ring

lemma smoothMax_bound (hδ : 0 < δ) (x y : ℝ) :
    max x y ≤ smoothMax δ x y ∧ smoothMax δ x y ≤ max x y + δ := by
  have hh := chi_bound hδ (y - x)
  have he : max x y = x + max 0 (y - x) := by
    rcases le_total x y with h | h
    · rw [max_eq_right h,max_eq_right (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left h,max_eq_left (sub_nonpos.mpr h),add_zero]
  rw [he,smoothMax,add_assoc]
  exact ⟨add_le_add le_rfl hh.1,add_le_add le_rfl hh.2⟩

lemma smoothMax_mono (hδ : 0 < δ) {x y x' y' : ℝ} (hx : x ≤ x') (hy : y ≤ y') :
    smoothMax δ x y ≤ smoothMax δ x' y' := by
  have h (a b c : ℝ) (hbc : b ≤ c) : smoothMax δ a b ≤ smoothMax δ a c :=
    add_le_add le_rfl (chi_mono δ (sub_le_sub hbc le_rfl))
  apply le_trans (h x y y' hy)
  rw [smoothMax_comm hδ x y',smoothMax_comm hδ x' y']
  exact h y' x x' hx

lemma smoothMax_translate (δ x y a : ℝ) :
    smoothMax δ (x + a) (y + a) = smoothMax δ x y + a := by
  unfold smoothMax
  rw [add_sub_add_right_eq_sub]
  ring

/-- Exact agreement on a neighbourhood of every point in the strict collar. -/
lemma smoothMax_germ {X : Type*} [TopologicalSpace X] {x : X} {u v : X → ℝ}
    (hδ : 0 < δ) (hu : ContinuousAt u x) (hv : ContinuousAt v x) (h : v x + δ < u x) :
    (fun t => smoothMax δ (u t) (v t)) =ᶠ[𝓝 x] u := by
  have hc : ContinuousAt (fun y => u y - (v y + δ)) x :=
    hu.sub (hv.add continuousAt_const)
  filter_upwards [hc.tendsto.eventually (lt_mem_nhds (sub_pos.mpr h))] with y hy
  exact smoothMax_left hδ (sub_pos.mp hy).le

lemma smoothMax_le (hδ : 0 < δ) (x y : ℝ) :
    smoothMax δ x y ≤ max (x + δ) y := by
  rcases le_total (x + δ) y with h | h
  · rw [smoothMax_right hδ h,max_eq_right h]
  · rw [max_eq_left h]
    exact (smoothMax_mono hδ le_rfl h).trans (smoothMax_right hδ le_rfl).le

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
