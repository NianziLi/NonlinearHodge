import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalProjectionSplit
import ComplexFiberBundle.Geometry.HodgeVariation.ProjectedParameterRate

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E M L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {P S G ι κ η : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [Group G] [TopologicalSpace G]
    {A : Atlas P E S G ι} {D : Charts S M κ} {H : Charts G L η}

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {U : Set W} {J : ι → W × E → E →L[ℝ] E} {j : κ → W × M → M →L[ℝ] M}

/-- Smoothness and the complex parameter equation descend through the
projection of any smooth principal bundle in its given charts. -/
theorem Principal.projected_family (pr : Principal A D H) (hU : IsOpen U)
    (hJ : ∀ i, ContDiffOn ℝ ∞ (J i) (U ×ˢ (A.c i).target))
    (hB : ∀ i, ∀ p ∈ U ×ˢ (A.c i).target, ∀ b v,
      fderiv ℝ (fun t => J i (t,p.2)) p.1 (Complex.I • b) v =
        J i p (fderiv ℝ (fun t => J i (t,p.2)) p.1 b v))
    (hπ : ∀ t ∈ U, ∀ i k x, x ∈ (A.c i).target →
      A.π ((A.c i).symm x) ∈ (D.c k).source → ∀ v,
      fderiv ℝ (principalProjection A D i k) x (J i (t,x) v) =
        j k (t,principalProjection A D i k x) (fderiv ℝ (principalProjection A D i k) x v)) :
    (∀ k, ContDiffOn ℝ ∞ (j k) (U ×ˢ (D.c k).target)) ∧
    (∀ k, ∀ p ∈ U ×ˢ (D.c k).target, ∀ b w,
      fderiv ℝ (fun t => j k (t,p.2)) p.1 (Complex.I • b) w =
        j k p (fderiv ℝ (fun t => j k (t,p.2)) p.1 b w)) := by
  have local_data (k : κ) (p : W × M) (hp : p ∈ U ×ˢ (D.c k).target) :
      ContDiffAt ℝ ∞ (j k) p ∧ ∀ b w,
      fderiv ℝ (fun t => j k (t,p.2)) p.1 (Complex.I • b) w =
        j k p (fderiv ℝ (fun t => j k (t,p.2)) p.1 b w) := by
    let s := (D.c k).symm p.2
    obtain ⟨C⟩ := pr.patches s
    obtain ⟨i,hi⟩ := A.cover (C.σ s)
    let x := A.c i (C.σ s)
    have hx : x ∈ (A.c i).target := (A.c i).map_source hi
    have hp₀ : A.π ((A.c i).symm x) = s := by
      rw [show (A.c i).symm x = C.σ s from (A.c i).left_inv hi,C.projects s C.mem]
    have hk : A.π ((A.c i).symm x) ∈ (D.c k).source := by
      rw [hp₀]
      exact (D.c k).map_target hp.2
    let ρ := principalProjection A D i k
    have he : ρ x = p.2 := by
      simp only [ρ,principalProjection,hp₀,s,(D.c k).right_inv hp.2]
    obtain ⟨σ,hσ,hs⟩ := pr.local_projection_section hx hk
    change σ (ρ x) = x at hσ
    change ∀ᶠ z in 𝓝 (ρ x), _ at hs
    rw [he] at hσ hs
    have hx' : (p.1,x) ∈ U ×ˢ (A.c i).target := ⟨hp.1,hx⟩
    have hsm : ContDiffAt ℝ ∞ (J i) (p.1,x) :=
      (hJ i).contDiffAt ((hU.prod (A.c i).open_target).mem_nhds hx')
    have hj : ContDiffAt ℝ ∞ (j k) p := by
      apply projected_contDiffAt (J := J i) (σ := σ) (ρ := ρ)
      · rwa [hσ]
      · filter_upwards [hs] with y hy
        exact ⟨hy.2.2.1,pr.projection i k _ hy.1 hy.2.1,hy.2.2.2⟩
      · filter_upwards [continuousAt_snd.tendsto.eventually hs,
          continuousAt_fst.tendsto.eventually (hU.eventually_mem hp.1)] with q hq hq'
        intro v
        have hh := hπ q.1 hq' i k _ hq.1 hq.2.1 v
        rw [hq.2.2.2] at hh
        exact hh
    refine ⟨hj,?_⟩
    apply projected_parameter_rate (J := fun t => J i (t,x)) (j := fun t => j k (t,p.2))
      (pr.projection_surjective hx hk) _ _ _ (hB i _ hx')
    · exact (hsm.differentiableAt (by simp)).comp (f := fun t => (t,x)) p.1
        (differentiableAt_id.prodMk (differentiableAt_const _))
    · exact (hj.differentiableAt (by simp)).comp (f := fun t => (t,p.2)) p.1
        (differentiableAt_id.prodMk (differentiableAt_const _))
    · filter_upwards [hU.eventually_mem hp.1] with t ht
      intro v
      have hh := hπ t ht i k x hx hk v
      rw [show principalProjection A D i k x = p.2 from he] at hh
      exact hh
  exact ⟨fun k p hp => (local_data k p hp).1.contDiffWithinAt,
    fun k p hp => (local_data k p hp).2⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
