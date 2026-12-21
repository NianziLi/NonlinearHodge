import NonlinearBKNMorphism.Cohomology.Sections.ExactForms
import NonlinearBKNMorphism.Cohomology.Sections.IntervalSmooth
import NonlinearBKNMorphism.Geometry.Coupling.Closed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The interval homotopy operator on two-forms

Contraction with the time direction and integration from zero to one
define a one-form on the parameter domain. For a closed two-form its
exterior derivative is the final restriction minus the initial one.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Set MeasureTheory Coupling
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Contract a two-form with the unit time vector and restrict to the
spatial directions. -/
def timeSlice : TwoForm (ℝ × E) →L[ℝ] E →L[ℝ] ℝ :=
  let c : TwoForm (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] (ℝ × E) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
  let ev := ContinuousLinearMap.apply ℝ ((ℝ × E) [⋀^Fin 1]→L[ℝ] ℝ) ((1, 0) : ℝ × E)
  let pre := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 1) (F := ℝ)
    (ContinuousLinearMap.inr ℝ ℝ E)
  (asOne (C := E)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (pre.comp (ev.comp c))

theorem timeSlice_apply (A : TwoForm (ℝ × E)) (v : E) :
    timeSlice A v = A ![(1, 0), (0, v)] := by
  change A (Matrix.vecCons (1, 0) (fun _ : Fin 1 => (0, v))) = _
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The unit interval homotopy operator in degree two. -/
def intervalPrimitive (Ω : ℝ × E → TwoForm (ℝ × E)) (x : E) : E →L[ℝ] ℝ :=
  ∫ t in (0 : ℝ)..1, timeSlice (Ω (t, x))

variable {U : Set E} {Ω : ℝ × E → TwoForm (ℝ × E)}

private theorem slice_regular (hΩ : ContDiffOn ℝ ∞ Ω (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (timeSlice ∘ Ω) (univ ×ˢ U) :=
  timeSlice.contDiff.comp_contDiffOn hΩ

theorem contDiffOn_intervalPrimitive (ho : IsOpen U) (hΩ : ContDiffOn ℝ ∞ Ω (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (intervalPrimitive Ω) U := by
  unfold intervalPrimitive
  simpa only [Function.comp_def] using contDiffOn_unitInterval ho (slice_regular hΩ)

theorem intervalPrimitive_apply (ho : IsOpen U) (hΩ : ContDiffOn ℝ ∞ Ω (univ ×ˢ U))
    (x : E) (hx : x ∈ U) (v : E) :
    intervalPrimitive Ω x v = ∫ t in (0 : ℝ)..1, Ω (t, x) ![(1, 0), (0, v)] := by
  have hc : Continuous fun t : ℝ => timeSlice (Ω (t, x)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have ht := (slice_regular hΩ).contDiffAt ((isOpen_univ.prod ho).mem_nhds
      (show (t, x) ∈ univ ×ˢ U from ⟨mem_univ _, hx⟩))
    exact ht.continuousAt.comp (f := fun s : ℝ => (s, x)) (continuousAt_id.prodMk continuousAt_const)
  rw [intervalPrimitive, ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _) v]
  simp only [timeSlice_apply]

private theorem slice_derivative {x : E} {t : ℝ}
    (hd : DifferentiableAt ℝ Ω (t, x)) (hc : extDeriv Ω (t, x) = 0) (v w : E) :
    HasDerivAt (fun s : ℝ => Ω (s, x) ![(0, v), (0, w)])
      (fderiv ℝ (timeSlice ∘ Ω) (t, x) (0, v) w -
        fderiv ℝ (timeSlice ∘ Ω) (t, x) (0, w) v) t := by
  have h := extDeriv_constant_triple (t, x) hd (1, 0) (0, v) (0, w)
  rw [hc] at h
  change (0 : ℝ) = _ at h
  simp only [fderiv_continuousAlternatingMap_apply_const_apply hd] at h
  have he : fderiv ℝ (timeSlice ∘ Ω) (t, x) (0, v) w -
      fderiv ℝ (timeSlice ∘ Ω) (t, x) (0, w) v =
      fderiv ℝ Ω (t, x) (1, 0) ![(0, v), (0, w)] := by
    rw [fderiv_comp (t, x) timeSlice.differentiableAt hd, timeSlice.fderiv]
    simp only [ContinuousLinearMap.comp_apply, timeSlice_apply]
    linarith
  rw [he]
  have ht : HasDerivAt (fun s : ℝ => (s, x)) ((1, 0) : ℝ × E) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  exact (hd.hasFDerivAt.continuousAlternatingMap_apply_const
    ![(0, v), (0, w)]).comp_hasDerivAt t ht

/-- Closedness on the product identifies the exterior derivative of the
interval integral with the difference of the endpoint forms. -/
theorem extDeriv_intervalPrimitive (ho : IsOpen U) (hΩ : ContDiffOn ℝ ∞ Ω (univ ×ˢ U))
    (hc : ∀ z ∈ univ ×ˢ U, extDeriv Ω z = 0) (x : E) (hx : x ∈ U) (v w : E) :
    extDeriv (asOne ∘ intervalPrimitive Ω) x ![v, w] =
      Ω (1, x) ![(0, v), (0, w)] - Ω (0, x) ![(0, v), (0, w)] := by
  let g (v : E) (t : ℝ) := fderiv ℝ (timeSlice ∘ Ω) (t, x) (0, v)
  have hg (v : E) : Continuous (g v) := by
    rw [continuous_iff_continuousAt]
    intro t
    have ht := (slice_regular hΩ).contDiffAt ((isOpen_univ.prod ho).mem_nhds
      (show (t, x) ∈ univ ×ˢ U from ⟨mem_univ _, hx⟩))
    exact ((ht.continuousAt_fderiv (by simp)).comp (f := fun s : ℝ => (s, x))
      (continuousAt_id.prodMk continuousAt_const)).clm_apply continuousAt_const
  have hd (a b : E) : fderiv ℝ (intervalPrimitive Ω) x a b =
      ∫ t in (0 : ℝ)..1, g a t b := by
    have h : fderiv ℝ (intervalPrimitive Ω) x a = ∫ t in (0 : ℝ)..1, g a t :=
      fderiv_unitInterval ho (slice_regular hΩ) x hx a
    rw [h, ContinuousLinearMap.intervalIntegral_apply ((hg a).intervalIntegrable _ _) b]
  have hi (a b : E) : IntervalIntegrable (fun t => g a t b) volume 0 1 :=
    ((hg a).clm_apply continuous_const).intervalIntegrable _ _
  have hs := (contDiffOn_intervalPrimitive ho hΩ).contDiffAt (ho.mem_nhds hx)
  rw [extDeriv_asOne (hs.differentiableAt (by simp)), hd, hd,
    ← intervalIntegral.integral_sub (hi v w) (hi w v)]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => Ω (t, x) ![(0, v), (0, w)]) ?_ ((hi v w).sub (hi w v))
  intro t _
  have ht : (t, x) ∈ univ ×ˢ U := ⟨mem_univ _, hx⟩
  exact slice_derivative ((hΩ.contDiffAt ((isOpen_univ.prod ho).mem_nhds ht)).differentiableAt
    (by simp)) (hc _ ht) v w

end NonlinearBKNMorphism.Bochner

