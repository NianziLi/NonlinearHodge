import ComplexFiberBundle.Geometry.HodgeVariation.RegularSlice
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
    {K : P →L[ℂ] M} {j : P →L[ℂ] E} {T : H →L[ℂ] P}

omit [CompleteSpace G] [CompleteSpace E] in
/-- Select only directions whose low measurements survive in the
quotient by the completed orbit. The dimension may drop at this step. -/
theorem transverse_subspace (U : G →L[ℂ] E) (V : H →L[ℂ] E) :
    ∃ (d : ℕ) (b : (Fin d → ℂ) →L[ℂ] H),
      (∀ x, V (b x) ∈ range U → x = 0) ∧
      ∀ y, ∃ g x, U g + V (b x) = V y := by
  let S := (U.range).comap V.toLinearMap
  let q := S.mkQ
  obtain ⟨t,ht⟩ := q.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr S.mkQ_surjective)
  let e := (Module.finBasis ℂ (H ⧸ S)).equivFun.symm
  let b := (t.comp e.toLinearMap).toContinuousLinearMap
  have he (x) : q (b x) = e x := DFunLike.congr_fun ht (e x)
  have hk (x) : q x = 0 ↔ V x ∈ range U := by
    rw [← LinearMap.mem_ker,show q = S.mkQ from rfl,Submodule.ker_mkQ]
    exact Iff.rfl
  refine ⟨_,b,?_,?_⟩
  · intro x hx
    apply e.injective
    rw [← he,(hk _).mpr hx,map_zero]
  · intro y
    obtain ⟨x,hx⟩ := e.surjective (q y)
    have h : V (y - b x) ∈ range U := (hk _).mp (by rw [map_sub,he,hx,sub_self])
    obtain ⟨g,hg⟩ := h
    exact ⟨g,x,by rw [hg,map_sub,sub_add_cancel]⟩

/-- Integrate any finite system of high-level tangent directions.
The original equation is restricted to those directions and a bounded
normal right inverse. It needs no gauge equation on the high space. -/
theorem integrate_subspace (hs : Function.Surjective K)
    (hT : ∀ h, K (T h) = 0) {f : P → M}
    (hf : f 0 = 0) (sf : ContDiffAt ℂ 1 f 0) (df : HasFDerivAt f K 0) :
    ∃ s : H → P, s 0 = 0 ∧ ContDiffAt ℂ 1 s 0 ∧ HasFDerivAt s T 0 ∧
      (∀ᶠ h in 𝓝 0, f (s h) = 0) ∧
      ∃ R : M →L[ℂ] P, (∀ w, K (R w) = w) ∧
        ∀ᶠ p : H × M in 𝓝 0, f (T p.1 + R p.2) = 0 → T p.1 + R p.2 = s p.1 := by
  let _ := FiniteDimensional.completeSpace ℂ H
  obtain ⟨R,hR⟩ := hilbertRightInverse K hs
  let b := T.coprod R
  have eqn : Equation (f ∘ b) := by
    have df' : HasFDerivAt f K (b 0) := by simpa only [map_zero] using df
    have sf' : ContDiffAt ℂ 1 f (b 0) := by simpa only [map_zero] using sf
    have hp : K.comp b = ContinuousLinearMap.snd ℂ H M := by
      apply ContinuousLinearMap.ext
      intro v
      change K (T v.1 + R v.2) = v.2
      rw [map_add,hT,hR,zero_add]
    refine ⟨by simp [hf],sf'.comp 0 b.contDiff.contDiffAt,?_⟩
    rw [← hp]
    exact df'.comp 0 b.hasFDerivAt
  obtain ⟨φ,hφ,sφ,dφ,hsol,hu⟩ := graph eqn
  let r := fun h => (h,φ h)
  have hr : r 0 = 0 := Prod.ext rfl hφ
  have sr : ContDiffAt ℂ 1 r 0 := contDiffAt_id.prodMk sφ
  have dr : HasFDerivAt r (ContinuousLinearMap.inl ℂ H M) 0 :=
    (hasFDerivAt_id (0 : H)).prodMk dφ
  refine ⟨b ∘ r,by simp only [Function.comp_apply,hr,map_zero],
    b.contDiff.contDiffAt.comp 0 sr,?_,hsol,R,hR,?_⟩
  · have hd : b.comp (ContinuousLinearMap.inl ℂ H M) = T := by
      apply ContinuousLinearMap.ext
      intro h
      change T h + R 0 = T h
      rw [map_zero,add_zero]
    rw [← hd]
    exact b.hasFDerivAt.comp 0 dr
  · filter_upwards [hu] with p hp
    intro h
    exact congrArg b (show p = r p.1 from Prod.ext rfl (hp h))

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
