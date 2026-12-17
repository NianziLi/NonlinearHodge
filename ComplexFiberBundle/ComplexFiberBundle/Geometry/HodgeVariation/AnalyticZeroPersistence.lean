import Mathlib.Analysis.Complex.AbsMax

open Filter Topology Set Metric
namespace ComplexFiberBundle.Analysis.ComplexAnalysis

/-- The reciprocal would attain its maximum modulus on the boundary. -/
private theorem exists_disk_zero {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ sphere (0 : ℂ) r, ‖f 0‖ < ‖f z‖) :
    ∃ z ∈ closedBall (0 : ℂ) r, f z = 0 := by
  by_contra! hn
  have hd : DiffContOnCl ℂ (fun z => (f z)⁻¹) (closedBall (0 : ℂ) r) :=
    isClosed_closedBall.diffContOnCl_iff.mpr fun z hz =>
      ((h z hz).inv (hn z hz)).differentiableWithinAt
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr.le
  obtain ⟨z,hz,hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    isBounded_closedBall ⟨0,h0⟩ hd
  have he : ‖(f 0)⁻¹‖ ≤ ‖(f z)⁻¹‖ := hm (subset_closure h0)
  rw [frontier_closedBall _ hr.ne'] at hz
  rw [norm_inv,norm_inv] at he
  exact (not_lt.mpr he) (inv_strictAnti₀ (norm_pos_iff.mpr (hn 0 h0)) (hb z hz))

/-- An isolated zero survives small analytic perturbations of the parameters.
The zero need not be simple, and the assertion makes no choice of a branch. -/
theorem analytic_zero_persistence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {F : E × ℂ → ℂ} {x : E} (h : AnalyticAt ℂ F (x,0))
    (h₀ : F (x,0) = 0) (hiso : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F (x,z) ≠ 0)
    {U : Set (E × ℂ)} (hu : U ∈ 𝓝 (x,0)) :
    ∀ᶠ y in 𝓝 x, ∃ z, (y,z) ∈ U ∧ F (y,z) = 0 := by
  have hs : ∀ᶠ q in 𝓝 (x,(0 : ℂ)), AnalyticAt ℂ F q ∧ q ∈ U :=
    h.eventually_analyticAt.and hu
  have hx : ContinuousAt (fun z : ℂ => (x,z)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  obtain ⟨r,hr,hin⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hx.eventually hs.eventually_nhds).and (eventually_nhdsWithin_iff.mp hiso))
  have hU : ∀ᶠ y in 𝓝 x, ∀ z ∈ closedBall (0 : ℂ) r,
      AnalyticAt ℂ F (y,z) ∧ (y,z) ∈ U :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
      fun z hz => (hin hz).1
  have hbd : ∀ᶠ y in 𝓝 x, ∀ z ∈ sphere (0 : ℂ) r, ‖F (y,0)‖ < ‖F (y,z)‖ := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro z hz
    have hp := hin (sphere_subset_closedBall hz)
    have hne : z ≠ 0 := by
      intro he
      subst z
      exact hr.ne (by simpa only [mem_sphere,dist_self] using hz)
    have hol : AnalyticAt ℂ F (x,z) := hp.1.self_of_nhds.1
    have h₁ : ContinuousAt (fun q : E × ℂ => ‖F (q.1,0)‖) (x,z) :=
      (h.continuousAt.comp (f := fun q : E × ℂ => (q.1,0))
        (continuousAt_fst.prodMk continuousAt_const)).norm
    have h₂ : ContinuousAt (fun q : E × ℂ => ‖F q‖) (x,z) := hol.continuousAt.norm
    apply h₁.eventually_lt h₂
    change ‖F (x,0)‖ < ‖F (x,z)‖
    rw [h₀,norm_zero]
    exact norm_pos_iff.mpr (hp.2 hne)
  filter_upwards [hU,hbd] with y hy hb
  obtain ⟨z,hz,he⟩ := exists_disk_zero (f := fun z => F (y,z)) hr (fun z hz =>
    (hy z hz).1.differentiableAt.comp z (f := fun w : ℂ => (y,w))
      ((differentiableAt_const y).prodMk differentiableAt_id)) hb
  exact ⟨z,(hy z hz).2,he⟩

end ComplexFiberBundle.Analysis.ComplexAnalysis
