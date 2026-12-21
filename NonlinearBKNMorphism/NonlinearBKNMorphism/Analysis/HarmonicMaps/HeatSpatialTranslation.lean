import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatCoefficientTranslation
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrozenTranslation

noncomputable section
open scoped ContDiff BoundedContinuousFunction
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace S]
    {u : ℝ × E → F}

/-- A smooth translation family gives joint continuity and smooth spatial slices. -/
theorem spatialSmooth
    (h : SmoothBoundedFamily (fun a : E => fun p : ℝ × E => u (p.1,p.2+a))) :
    Continuous u ∧ ∀ t : ℝ, ContDiff ℝ ∞ (fun y => u (t,y)) := by
  obtain ⟨U,hU,he⟩ := h
  constructor
  · have e : u = ⇑(U 0) := funext fun p => by simp [he]
    rw [e]
    exact (U 0).continuous
  intro t
  let L : ((ℝ × E) →ᵇ F) →L[ℝ] F := BoundedContinuousFunction.evalCLM ℝ (t,0)
  have e : (fun y => u (t,y)) = L ∘ U := funext fun y => by
    change u (t,y) = U y (t,0)
    simp [he]
  rw [e]
  exact L.contDiff.comp hU

/-- Evaluation of a bounded-function valued linear map at its spatial parameter. -/
private def evaluateLinearField [FiniteDimensional ℝ E] :
    (E →L[ℝ] (S →ᵇ F)) →L[ℝ] (S →ᵇ (E →L[ℝ] F)) := by
  let A (L : E →L[ℝ] (S →ᵇ F)) (p : S) : E →L[ℝ] F :=
    (BoundedContinuousFunction.evalCLM ℝ p).comp L
  have hc (L : E →L[ℝ] (S →ᵇ F)) : Continuous (A L) :=
    continuous_clm_apply.mpr fun x => (L x).continuous
  have hb (L : E →L[ℝ] (S →ᵇ F)) (p : S) : ‖A L p‖ ≤ ‖L‖ :=
    (A L p).opNorm_le_bound (norm_nonneg _) fun x =>
      ((L x).norm_coe_le_norm p).trans (L.le_opNorm x)
  let B : (E →L[ℝ] (S →ᵇ F)) →ₗ[ℝ] (S →ᵇ (E →L[ℝ] F)) :=
    { toFun := fun L => BoundedContinuousFunction.ofNormedAddCommGroup (A L) (hc L) ‖L‖ (hb L)
      map_add' := fun L R => BoundedContinuousFunction.ext fun p =>
        ContinuousLinearMap.ext fun x => rfl
      map_smul' := fun c L => BoundedContinuousFunction.ext fun p =>
        ContinuousLinearMap.ext fun x => rfl }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (σ := RingHom.id ℝ)
    (E := E →L[ℝ] (S →ᵇ F)) (F := S →ᵇ (E →L[ℝ] F)) B 1 ?_
  intro L
  rw [one_mul]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg L)).mpr
  exact hb L

private theorem evaluateLinearField_apply [FiniteDimensional ℝ E]
    (L : E →L[ℝ] (S →ᵇ F)) (p : S) :
    evaluateLinearField L p = (BoundedContinuousFunction.evalCLM ℝ p).comp L := rfl

/-- Spatial differentiation preserves smooth dependence of the translates in uniform norm. -/
theorem translatedDerivative [FiniteDimensional ℝ E]
    (h : SmoothBoundedFamily (fun a : E => fun p : ℝ × E => u (p.1,p.2+a))) :
    SmoothBoundedFamily (fun a : E => fun p : ℝ × E =>
      fderiv ℝ (fun y => u (p.1,y)) (p.2+a)) := by
  obtain ⟨U,hU,he⟩ := h
  have hd : ContDiff ℝ ∞ (fderiv ℝ U) := hU.fderiv_right (by simp)
  refine ⟨evaluateLinearField ∘ fderiv ℝ U, ?_, ?_⟩
  · refine ContDiff.comp ?_ hd
    exact ContinuousLinearMap.contDiff _
  intro a p
  rw [Function.comp_apply, evaluateLinearField_apply]
  let L : ((ℝ × E) →ᵇ F) →L[ℝ] F := BoundedContinuousFunction.evalCLM ℝ p
  have e : (fun b => u (p.1,p.2+b)) = L ∘ U := funext fun b => (he b p).symm
  change L.comp (fderiv ℝ U a) = fderiv ℝ (fun y => u (p.1,y)) (p.2+a)
  rw [← fderiv_comp_add_left (𝕜 := ℝ) (f := fun y => u (p.1,y)) p.2, e]
  exact (L.hasFDerivAt.comp a (hU.differentiable (by simp) a).hasFDerivAt).fderiv.symm

/-- A single bound controls all values and all spatial derivatives, uniformly also in time. -/
theorem spatialFirstBound
    (h : SmoothBoundedFamily (fun a : E => fun p : ℝ × E => u (p.1,p.2+a))) :
    ∃ L : ℝ, ∀ r x, FirstBound (fun y => u (r,y)) x L := by
  have hs := (spatialSmooth h).2
  obtain ⟨U,hU,he⟩ := h
  let M := max ‖U 0‖ ‖fderiv ℝ U 0‖
  have hM : FirstBound U 0 M :=
    ⟨hU.differentiable (by simp) _,le_max_left _ _,le_max_right _ _⟩
  refine ⟨M,fun r x => ?_⟩
  let L : ((ℝ × E) →ᵇ F) →L[ℝ] F := BoundedContinuousFunction.evalCLM ℝ (r,x)
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun v => ?_
    rw [one_mul]
    exact v.norm_coe_le_norm _
  have e : (fun y => L (U y)) = (fun y => u (r,x+y)) := funext fun y => he y (r,x)
  have h₀ := hM.post L hL
  rw [e] at h₀
  refine ⟨(hs r).differentiable (by simp) x, ?_, ?_⟩
  · simpa using h₀.val
  simpa only [fderiv_comp_add_left (f := fun y => u (r,y)) x,add_zero] using h₀.der

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
