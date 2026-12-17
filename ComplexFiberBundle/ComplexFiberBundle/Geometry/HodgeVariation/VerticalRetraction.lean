import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinSlice
import ComplexFiberBundle.Geometry.HodgeVariation.AnalyticParameters
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NonlinearHodge.PaperGeometry.HitchinSlice
namespace ComplexFiberBundle.Geometry.HodgeVariation.VerticalSlice
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

variable {B E Y : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {F : B × E → Y} {C : B →L[ℂ] Y} {D : E →L[ℂ] Y}


/-- A complex analytic retraction onto the solution germ which fixes the
base exactly. Surjectivity is required only in the vertical direction. -/
theorem solution_retraction (hz : F 0 = 0) (hs : ContDiffAt ℂ 1 F 0)
    (hd : HasFDerivAt F (C.coprod D) 0) (S : Y →L[ℂ] E)
    (hS : ∀ y, D (S y) = y) :
    ∃ r : B × E → B × E, r 0 = 0 ∧ ContDiffAt ℂ 1 r 0 ∧
      ∀ᶠ p in 𝓝 (0 : B × E),
        (r p).1 = p.1 ∧ F (r p) = 0 ∧ (F p = 0 → r p = p) := by
  let L := C.coprod D
  let J := (ContinuousLinearMap.inr ℂ B E).comp S
  have hJ (y : Y) : L (J y) = y := by
    change C 0 + D (S y) = y
    rw [map_zero,hS,zero_add]
  let Ψ : B × E → B × E := fun p => p + J (F p - L p)
  let P := (ContinuousLinearMap.id ℂ (B × E)) - J.comp L
  have hΨ (p : B × E) : L (Ψ p) = F p := by
    unfold Ψ
    rw [map_add,hJ]
    abel
  have hP (p : B × E) : L (P p) = 0 := by
    change L (p - J (L p)) = 0
    rw [map_sub,hJ,sub_self]
  have h₀ : Ψ 0 = 0 := by simp [Ψ,hz]
  have h₁ : ContDiffAt ℂ 1 Ψ 0 :=
    contDiffAt_id.add (J.contDiff.contDiffAt.comp 0 (hs.sub L.contDiff.contDiffAt))
  let I := ContinuousLinearEquiv.refl ℂ (B × E)
  have dΨ : HasFDerivAt Ψ I.toContinuousLinearMap 0 := by
    have d : HasFDerivAt F L 0 := hd
    have d' := (hasFDerivAt_id (𝕜 := ℂ) (0 : B × E)).add
      (J.hasFDerivAt.comp _ (d.sub L.hasFDerivAt))
    refine d'.congr_fderiv ?_
    ext x
    all_goals simp [I]
  let i := h₁.localInverse dΨ one_ne_zero
  have hi : i 0 = 0 := by
    have h : i (Ψ 0) = 0 := h₁.localInverse_apply_image dΨ one_ne_zero
    rwa [h₀] at h
  have ci : ContDiffAt ℂ 1 i 0 := by
    have h : ContDiffAt ℂ 1 i (Ψ 0) := h₁.to_localInverse dΨ one_ne_zero
    rwa [h₀] at h
  have hstrict := h₁.hasStrictFDerivAt dΨ one_ne_zero
  have e₁ : ∀ᶠ p in 𝓝 0, i (Ψ p) = p := hstrict.eventually_left_inverse
  have e₂ : ∀ᶠ p in 𝓝 0, Ψ (i p) = p := by
    have h : ∀ᶠ p in 𝓝 (Ψ 0), Ψ (i p) = p := hstrict.eventually_right_inverse
    rwa [h₀] at h
  have ct : ContDiffAt ℂ 1 i (P 0) := by rwa [map_zero]
  refine ⟨i ∘ P,by simp [hi],ct.comp _ P.contDiff.contDiffAt,?_⟩
  have cP : Tendsto P (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (P.continuous.continuousAt (x := 0)).tendsto
  filter_upwards [e₁,cP.eventually e₂] with p hp he
  refine ⟨?_,(hΨ _).symm.trans ((congrArg L he).trans (hP p)),?_⟩
  · have eq := congrArg Prod.fst he
    change (i (P p)).1 + 0 = p.1 - 0 at eq
    simpa using eq
  · intro h
    have hep : Ψ p = P p := by
      change p + J (F p - L p) = p - J (L p)
      rw [h,zero_sub,map_neg,sub_eq_add_neg]
    exact (congrArg i hep.symm).trans hp

end ComplexFiberBundle.Geometry.HodgeVariation.VerticalSlice
