import ComplexFiberBundle.Geometry.HodgeVariation.HiggsOrbitDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Analytic.Inverse

noncomputable section
open Set Filter Module
open scoped Topology Classical ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n m : ℕ}

/-- Split the differential using coordinates on its actual kernel. -/
theorem kernel_pair (L : Coord n →L[ℂ] Coord m) (R : Coord m →L[ℂ] Coord n)
    (hr : ∀ x, L (R x) = x) :
    ∃ (k : ℕ) (i : Coord k →L[ℂ] Coord n) (q : Coord n →L[ℂ] Coord k),
      (∀ y, L (i y) = 0) ∧ (∀ y, q (i y) = y) ∧ (∀ x, L x = 0 → i (q x) = x) := by
  let K := LinearMap.ker L.toLinearMap
  let k := Module.finrank ℂ K
  let e : Coord k ≃L[ℂ] K := (Module.finBasis ℂ K).equivFun.symm.toContinuousLinearEquiv
  let i := K.subtypeL.comp e.toContinuousLinearMap
  let J : Coord n →L[ℂ] K :=
    (ContinuousLinearMap.id ℂ (Coord n) - R.comp L).codRestrict K (by
      intro x
      change L (x - R (L x)) = 0
      rw [map_sub,hr,sub_self])
  let q := e.symm.toContinuousLinearMap.comp J
  have hJ (x : Coord n) (hx : L x = 0) : (J x).val = x := by
    change x - R (L x) = x
    rw [hx,map_zero,sub_zero]
  have hi (y : Coord k) : L (i y) = 0 := (e y).property
  refine ⟨k,i,q,hi,?_,?_⟩
  · intro y
    change e.symm (J (i y)) = y
    rw [show J (i y) = e y from Subtype.ext (hJ _ (hi y)),e.symm_apply_apply]
  · intro x hx
    change (e (e.symm (J x))).val = x
    rw [e.apply_symm_apply,hJ x hx]

/-- After translating the source, correct the nonlinear remainder by a
linear right inverse. This produces a chart with identity differential. -/
theorem straighten_level {P : Coord n → Coord m} {p : Coord n}
    (hp : AnalyticAt ℂ P p) (L : Coord n →L[ℂ] Coord m)
    (hL : HasFDerivAt P L p) (R : Coord m →L[ℂ] Coord n) (hr : ∀ y, L (R y) = y) :
    ∃ (T S : Coord n → Coord n), T p = 0 ∧ S 0 = p ∧
      AnalyticAt ℂ T p ∧ AnalyticAt ℂ S 0 ∧
      HasFDerivAt S (ContinuousLinearMap.id ℂ (Coord n)) 0 ∧
      (∀ᶠ x in 𝓝 p, S (T x) = x) ∧ (∀ᶠ z in 𝓝 0, T (S z) = z) ∧
      ∀ x, L (T x) = P x - P p := by
  let t := fun x => x-p
  let T := fun x => t x + R (P x-P p-L (t x))
  have ht : AnalyticAt ℂ t p := analyticAt_id.sub analyticAt_const
  have ha : AnalyticAt ℂ T p :=
    ht.add ((R.analyticAt _).comp ((hp.sub analyticAt_const).sub ((L.analyticAt _).comp ht)))
  have h₀ : T p = 0 := by simp [T,t]
  have dt : HasFDerivAt t (ContinuousLinearMap.id ℂ (Coord n)) p :=
    (hasFDerivAt_id _).sub_const p
  have hd : HasFDerivAt T (ContinuousLinearMap.id ℂ (Coord n)) p := by
    have h := dt.fun_add (R.hasFDerivAt.comp p
      ((hL.sub_const (P p)).fun_sub (L.hasFDerivAt.comp p dt)))
    simp only [ContinuousLinearMap.comp_id,sub_self,ContinuousLinearMap.comp_zero,add_zero] at h
    exact h
  let i := ContinuousLinearEquiv.refl ℂ (Coord n)
  have hd' : HasStrictFDerivAt T i.toContinuousLinearMap p := by
    have h := ha.hasStrictFDerivAt
    rw [hd.fderiv] at h
    exact h
  let e := hd'.toOpenPartialHomeomorph T
  have hm : p ∈ e.source := hd'.mem_toOpenPartialHomeomorph_source
  have hs : AnalyticAt ℂ (⇑e.symm) (T p) := by
    obtain ⟨a,h⟩ := ha
    apply (e.hasFPowerSeriesAt_symm hm (p:=a) h (i:=i) ?_).analyticAt
    apply (continuousMultilinearCurryFin1 ℂ (Coord n) (Coord n)).injective
    exact (h.hasFDerivAt.unique hd).trans
      ((continuousMultilinearCurryFin1 ℂ (Coord n) (Coord n)).apply_symm_apply i.toContinuousLinearMap).symm
  refine ⟨T,e.symm,h₀,?_,ha,?_,?_,hd'.eventually_left_inverse,?_,?_⟩
  · rw [← h₀]; exact e.left_inv hm
  · rwa [← h₀]
  · rw [← h₀]; exact hd'.to_localInverse.hasFDerivAt
  · rw [← h₀]; exact hd'.eventually_right_inverse
  · intro x
    unfold T
    rw [map_add,hr]
    abel

/-- Analytic coordinates on a regular level. The differential of the
parametrization maps bijectively onto the kernel of the given derivative. -/
theorem level_chart {P : Coord n → Coord m} {p : Coord n} (hp : AnalyticAt ℂ P p)
    (hs : Function.Surjective (fderiv ℂ P p)) :
    ∃ (k : ℕ) (u : Coord k → Coord n) (v : Coord n → Coord k),
      u 0 = p ∧ v p = 0 ∧ AnalyticAt ℂ u 0 ∧ AnalyticAt ℂ v p ∧
      (∀ᶠ z in 𝓝 0, v (u z) = z ∧ P (u z) = P p) ∧
      (∀ᶠ x in 𝓝 p, P x = P p → u (v x) = x) ∧
      Function.Injective (fderiv ℂ u 0) ∧
      (∀ x, fderiv ℂ P p x = 0 ↔ ∃ y, fderiv ℂ u 0 y = x) := by
  let L := fderiv ℂ P p
  obtain ⟨R,hR⟩ := L.exists_rightInverse_of_surjective (L.range_eq_top_of_surjective hs)
  have hr (y : Coord m) : L (R y) = y := DFunLike.congr_fun hR y
  obtain ⟨k,i,q,hi,hq,hK⟩ := kernel_pair L R hr
  obtain ⟨T,S,hT,hS,ha,hb,hd,hx,hz,he⟩ :=
    straighten_level hp L hp.differentiableAt.hasFDerivAt R hr
  have h₀ : i 0 = 0 := map_zero _
  have du : fderiv ℂ (S ∘ i) 0 = i := by
    have hd' : HasFDerivAt S (ContinuousLinearMap.id ℂ (Coord n)) (i 0) := by rwa [h₀]
    exact (hd'.comp 0 i.hasFDerivAt).fderiv.trans (ContinuousLinearMap.id_comp _)
  refine ⟨k,S ∘ i,q ∘ T,?_,?_,?_,(q.analyticAt _).comp ha,?_,?_,?_,?_⟩
  · rw [Function.comp_apply,h₀,hS]
  · rw [Function.comp_apply,hT,map_zero]
  · exact (show AnalyticAt ℂ S (i 0) by rwa [h₀]).comp (i.analyticAt 0)
  · have ht : Tendsto i (𝓝 0) (𝓝 0) := by
      rw [← h₀]
      exact i.continuous.continuousAt
    filter_upwards [ht.eventually hz] with z h
    refine ⟨?_,sub_eq_zero.mp ?_⟩
    · rw [Function.comp_apply,Function.comp_apply,h,hq]
    · rw [← he,Function.comp_apply,h,hi]
  · filter_upwards [hx] with x h
    intro he'
    have hu := hK (T x) ((he x).trans (sub_eq_zero.mpr he'))
    rw [Function.comp_apply,Function.comp_apply,hu,h]
  · rw [du]
    exact Function.LeftInverse.injective hq
  · rw [du]
    intro x
    exact ⟨fun h => ⟨q x,hK x h⟩,by rintro ⟨y,rfl⟩; exact hi y⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
end
