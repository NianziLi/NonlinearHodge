import NonlinearBKNMorphism.Geometry.HodgeVariation.AnalyticResidualVanishing
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Geometry.PeriodMaps.MovingCechOperator

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix


open scoped NNReal


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]




variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (D : X →L[ℂ] E) (T : E →L[ℂ] X)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {w : W}

variable [CompleteSpace X] [CompleteSpace E] [CompleteSpace W]
  {ι : Type*} {F : W × X → E} {x : X}

/-- The change in the unknowns, with the external parameter fixed. -/
def vertical (F : W × X → E) (w : W) (x : X) :=
  (fderiv ℂ F (w,x)).comp (ContinuousLinearMap.inr ℂ W X)

theorem projected_implicit (hf : AnalyticAt ℂ F (w,x)) (h₀ : F (w,x) = 0)
    (A : E →L[ℂ] X) (ha : Function.LeftInverse A (vertical F w x)) :
    ∃ s : W → X, s w = x ∧ AnalyticAt ℂ s w ∧
      (∀ᶠ t in 𝓝 w, A (F (t,s t)) = 0) ∧
      ∀ᶠ z in 𝓝 (w,x), A (F z) = 0 ↔ s z.1 = z.2 := by
  let G := A ∘ F
  have hg : ContDiffAt ℂ ω G (w,x) :=
    A.contDiff.contDiffAt.comp _ hf.contDiffAt
  have hv : vertical G w x = ContinuousLinearMap.id ℂ X := by
    have hd : fderiv ℂ G (w,x) = A.comp (fderiv ℂ F (w,x)) :=
      (A.hasFDerivAt.comp _ hf.differentiableAt.hasFDerivAt).fderiv
    rw [vertical,hd]
    ext y
    exact ha y
  have hi : (vertical G w x).IsInvertible := by
    rw [hv]
    exact ⟨ContinuousLinearEquiv.refl ℂ X,rfl⟩
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hG₀ : G (w,x) = 0 := by simp [G,h₀]
  refine ⟨hg.implicitFunction hn hi,hg.implicitFunction_apply_self hn hi,
    (hg.contDiffAt_implicitFunction hn hi).analyticAt,?_,?_⟩
  · have h := hg.eventually_apply_implicitFunction hn hi
    rw [hG₀] at h
    exact h
  · have h := hg.eventually_apply_eq_iff_implicitFunction hn hi
    rw [hG₀] at h
    exact h

/-- Solve the full system. The compatibility relations may vary, and
their common kernel is required to lie in the vertical image only
at the center. -/
theorem constrained_implicit (hf : AnalyticAt ℂ F (w,x)) (h₀ : F (w,x) = 0)
    (hi : Function.Injective (vertical F w x))
    (ht : ∃ T : E →L[ℂ] X, IsCompactOperator (remainder (vertical F w x) T))
    (Q : ι → W × X → E →L[ℂ] ℂ)
    (hc : ∀ i, ContinuousAt (Q i) (w,x))
    (hq : ∀ i, ∀ᶠ z in 𝓝 (w,x), Q i z (F z) = 0)
    (hs : ∀ v, (∀ i, Q i (w,x) v = 0) → ∃ u, vertical F w x u = v) :
    ∃ s : W → X, s w = x ∧ AnalyticAt ℂ s w ∧
      (∀ᶠ t in 𝓝 w, F (t,s t) = 0) ∧
      ∀ᶠ z in 𝓝 (w,x), F z = 0 ↔ s z.1 = z.2 := by
  obtain ⟨T,hT⟩ := ht
  obtain ⟨A,_,hA⟩ := generalized_inverse (vertical F w x) T hT
  obtain ⟨s,hw,hsm,hproj,hsol⟩ := projected_implicit hf h₀ A (hA hi)
  let U : W → W × X := fun t => (t,s t)
  have hu : AnalyticAt ℂ U w :=
    (contDiffAt_id.prodMk (hsm.contDiffAt (n := ω))).analyticAt
  have he : U w = (w,x) := by simp [U,hw]
  have htu : Tendsto U (𝓝 w) (𝓝 (w,x)) := by
    have h := hu.continuousAt.tendsto
    rwa [he] at h
  have hf' : AnalyticAt ℂ (F ∘ U) w :=
    (show AnalyticAt ℂ F (U w) by rwa [he]).comp hu
  have hz : ∀ᶠ t in 𝓝 w, F (t,s t) = 0 := by
    refine analytic_residual hf' A (fun i => Q i ∘ U) ?_
      (fun i => htu.eventually (hq i)) hproj ?_
    · intro i
      have h : ContinuousAt (Q i) (U w) := by rw [he]; exact hc i
      exact h.comp hu.continuousAt
    · intro v hv hv'
      simp only [Function.comp_apply,he] at hv'
      obtain ⟨u,rfl⟩ := hs v hv'
      rw [hA hi u] at hv
      rw [hv,map_zero]
  refine ⟨s,hw,hsm,hz,?_⟩
  filter_upwards [hsol,(continuous_fst.tendsto (w,x)).eventually hz] with z ha hb
  refine ⟨fun h => ha.mp (by rw [h,map_zero]),fun h => ?_⟩
  rwa [h] at hb

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
