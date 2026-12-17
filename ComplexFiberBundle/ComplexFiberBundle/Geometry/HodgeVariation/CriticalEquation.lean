import ComplexFiberBundle.Geometry.HodgeVariation.RegularInjectionSlice

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.ComplexAnalysis
namespace RegularInjection

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ E] in
/-- At some point of a nonempty locus where the full differential vanishes,
there is a scalar analytic equation of the locus with nonzero differential.
Otherwise repeated directional differentiation would make every restriction
to a line constant to infinite order. -/
theorem critical_equation [Nontrivial E] {U : Set E} (ho : IsOpen U)
    {f : E → F} (ha : AnalyticOnNhd ℂ f U) (hi : InjOn f U)
    {x : E} (hx : x ∈ U) (hd : fderiv ℂ f x = 0) :
    ∃ (q : E → ℂ) (y : E), y ∈ U ∧ fderiv ℂ f y = 0 ∧ AnalyticOnNhd ℂ q U ∧
      (∀ z ∈ U, fderiv ℂ f z = 0 → q z = 0) ∧ fderiv ℂ q y ≠ 0 := by
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  by_contra hn
  have closed_under_diff (p : E → F) (hp : AnalyticOnNhd ℂ p U)
      (hz : ∀ z ∈ U, fderiv ℂ f z = 0 → p z = 0)
      (y : E) (hy : y ∈ U) (hfy : fderiv ℂ f y = 0) (v : E) :
      fderiv ℂ p y v = 0 := by
    by_contra h
    obtain ⟨R,hR⟩ := detect h
    refine hn ⟨R ∘ p,y,hy,hfy,fun z hz => (R.analyticAt _).comp (hp z hz),?_,?_⟩
    · intro z hz' hfz
      rw [Function.comp_apply,hz z hz' hfz,map_zero]
    · intro eq
      have d := (R.hasFDerivAt.comp y (hp y hy).differentiableAt.hasFDerivAt).fderiv
      rw [d] at eq
      exact hR (congrArg (fun L : E →L[ℂ] ℂ => L v) eq)
  obtain ⟨v,hv⟩ := exists_ne (0 : E)
  let b := fun t : ℂ => x + t • v
  have b0 : b 0 = x := by simp [b]
  have db (t : ℂ) : HasDerivAt b v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have ab : AnalyticAt ℂ b 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have nb : ∀ᶠ t in 𝓝 (0 : ℂ), b t ∈ U :=
    ab.continuousAt.eventually (ho.eventually_mem (by rwa [b0]))
  let g := fun t => f (b t) - f x
  have ag : AnalyticAt ℂ g 0 :=
    ((ha _ (show b 0 ∈ U by rwa [b0])).comp ab).sub analyticAt_const
  have step (p : E → F) (hp : AnalyticOnNhd ℂ p U) :
      AnalyticOnNhd ℂ (fun z => fderiv ℂ p z v) U :=
    fun z hz => ((ContinuousLinearMap.apply ℂ F v).analyticAt _).comp (hp z hz).fderiv
  have aux (k : ℕ) : ∃ p : E → F, AnalyticOnNhd ℂ p U ∧
      (∀ z ∈ U, fderiv ℂ f z = 0 → p z = 0) ∧
      iteratedDeriv (k+1) g =ᶠ[𝓝 0] p ∘ b := by
    induction k with
    | zero =>
      refine ⟨_,step f ha,fun z _ h => by rw [h]; rfl,?_⟩
      rw [iteratedDeriv_succ,iteratedDeriv_zero]
      filter_upwards [nb] with t ht
      exact (((ha _ ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t (db t)).sub_const (f x)).deriv
    | succ k ih =>
      obtain ⟨p,hp,hz,he⟩ := ih
      refine ⟨_,step p hp,fun z h h' => closed_under_diff p hp hz z h h' v,?_⟩
      rw [iteratedDeriv_succ]
      apply he.deriv.trans
      filter_upwards [nb] with t ht
      exact ((hp _ ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t (db t)).deriv
  have ht : analyticOrderAt g 0 = ⊤ := by
    apply ENat.eq_top_iff_forall_ge.mpr
    intro n
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ag).mpr
    intro k _
    cases k with
    | zero => simp [g,b0]
    | succ k =>
      obtain ⟨p,_,hz,he⟩ := aux k
      rw [he.self_of_nhds,Function.comp_apply,b0]
      exact hz _ hx hd
  have h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), g t = 0 ∧ b t ∈ U ∧ t ≠ 0 := by
    filter_upwards [(analyticOrderAt_eq_top.mp ht).filter_mono nhdsWithin_le_nhds,
      nb.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨t,ht,htU,ht0⟩ := h.exists
  have he := hi htU hx (sub_eq_zero.mp ht)
  have htv : t • v = 0 := add_eq_left.mp he
  exact (smul_eq_zero.mp htv).elim ht0 hv

end RegularInjection
end ComplexFiberBundle.Analysis.ComplexAnalysis
end
