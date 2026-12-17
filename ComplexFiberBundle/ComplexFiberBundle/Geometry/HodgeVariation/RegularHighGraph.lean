import ComplexFiberBundle.Geometry.HodgeVariation.RegularKernel
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open TwoLevelSlice
variable {E G N H : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]

variable {P M : Type} [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
    {D : E →L[ℂ] N} {U : G →L[ℂ] E} {V : H →L[ℂ] E}
    {e : ((G × H) × N) ≃L[ℂ] E}
    {K : P →L[ℂ] M} {j : P →L[ℂ] E} {T : H →L[ℂ] P}

omit [CompleteSpace G] [CompleteSpace E] [CompleteSpace N] in
/-- The high regularity equation contains the linear gauge condition.
Its kernel is recovered inside the low equation by uniqueness for
the homogeneous gauge fixed equation on orbit directions. -/
theorem high_kernel (he : ∀ v, e (v,0) = U v.1 + V v.2)
    (hD : ∀ v w, D (e (v,w)) = w)
    (hs : Function.Surjective K)
    (hT : ∀ h, K (T h) = 0) (hj : ∀ h, j (T h) = V h)
    (hk : ∀ x, K x = 0 → D (j x) = 0)
    (h₀ : ∀ x, K x = 0 → j x ∈ range U → x = 0) :
    ∃ b : (H × M) ≃L[ℂ] P, (∀ h, b (h,0) = T h) ∧ ∀ h w, K (b (h,w)) = w := by
  let _ := FiniteDimensional.completeSpace ℂ H
  apply splitSurjective K T hs
  · intro h h' hx
    have ht : V h = V h' := by rw [← hj,← hj,hx]
    have hu : e ((0,h),0) = e ((0,h'),0) := by rw [he,he]; exact congrArg (U 0 + ·) ht
    exact congrArg (fun x : (G × H) × N => x.1.2) (e.injective hu)
  · ext x
    constructor
    · rintro ⟨h,rfl⟩
      exact hT h
    · intro hx
      change K x = 0 at hx
      obtain ⟨⟨v,w⟩,hv⟩ := e.surjective (j x)
      have hw : w = 0 := (hD v w).symm.trans ((congrArg D hv).trans (hk x hx))
      subst w
      have ht : x - T v.2 = 0 := by
        apply h₀
        · rw [map_sub,hx,hT,sub_zero]
        · refine ⟨v.1,?_⟩
          rw [map_sub,hj,← hv,he,add_sub_cancel_right]
      exact ⟨v.2,(sub_eq_zero.mp ht).symm⟩

omit [CompleteSpace P] in
/-- Construct the complex slice in the original high regularity
space from a surjective linearization and its kernel coordinates. -/
theorem high_graph {b : (H × M) ≃L[ℂ] P} (hb : ∀ h, b (h,0) = T h)
    (hK : ∀ h w, K (b (h,w)) = w) {f : P → M}
    (hf : f 0 = 0) (sf : ContDiffAt ℂ 1 f 0) (df : HasFDerivAt f K 0) :
    ∃ s : H → P, s 0 = 0 ∧ ContDiffAt ℂ 1 s 0 ∧ HasFDerivAt s T 0 ∧
      (∀ᶠ h in 𝓝 0, f (s h) = 0) ∧
      ∀ᶠ z in 𝓝 0, f z = 0 → z = s (b.symm z).1 := by
  let _ := FiniteDimensional.completeSpace ℂ H
  have eqn : Equation (f ∘ b) := by
    have df' : HasFDerivAt f K (b 0) := by simpa only [map_zero] using df
    have sf' : ContDiffAt ℂ 1 f (b 0) := by simpa only [map_zero] using sf
    have hp : K.comp b.toContinuousLinearMap = ContinuousLinearMap.snd ℂ H M :=
      ContinuousLinearMap.ext fun v => hK v.1 v.2
    refine ⟨by simp [hf],sf'.comp 0 b.toContinuousLinearMap.contDiff.contDiffAt,?_⟩
    rw [← hp]
    exact df'.comp 0 b.toContinuousLinearMap.hasFDerivAt
  obtain ⟨φ,hφ,sφ,dφ,hsol,hu⟩ := graph eqn
  let r := fun h => (h,φ h)
  have hr : r 0 = 0 := Prod.ext rfl hφ
  have sr : ContDiffAt ℂ 1 r 0 := contDiffAt_id.prodMk sφ
  have dr : HasFDerivAt r (ContinuousLinearMap.inl ℂ H M) 0 :=
    (hasFDerivAt_id (0 : H)).prodMk dφ
  refine ⟨b ∘ r,by simp only [Function.comp_apply,hr,map_zero],
    b.toContinuousLinearMap.contDiff.contDiffAt.comp 0 sr,?_,hsol,?_⟩
  · have hd : b.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ H M) = T :=
      ContinuousLinearMap.ext hb
    rw [← hd]
    exact b.toContinuousLinearMap.hasFDerivAt.comp 0 dr
  · have ht : Tendsto b.symm (𝓝 0) (𝓝 0) := by
      simpa only [ContinuousAt,map_zero] using (b.symm.continuous.continuousAt (x := 0))
    filter_upwards [ht.eventually hu] with z hz
    intro hfz
    have h : b.symm z = r (b.symm z).1 := Prod.ext rfl (hz (by simpa using hfz))
    exact (b.apply_symm_apply z).symm.trans (congrArg b h)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
