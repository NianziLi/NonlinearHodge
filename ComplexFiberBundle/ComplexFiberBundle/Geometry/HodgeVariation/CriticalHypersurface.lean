import ComplexFiberBundle.Geometry.HodgeVariation.CriticalEquation
import ComplexFiberBundle.Geometry.HodgeVariation.AnalyticZeroPersistence

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.ComplexAnalysis
namespace RegularInjection

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- A regular scalar equation containing the zero set of J also cuts
out that set locally. Indeed, perturb each transverse disk and apply
persistence of the central zero. -/
theorem full_hypersurface {y : E} {J q : E → ℂ} (hj : AnalyticAt ℂ J y)
    (hj0 : J y = 0) (hq : AnalyticAt ℂ q y) (hq0 : q y = 0)
    (hn : fderiv ℂ q y ≠ 0)
    (hsub : ∀ᶠ z in 𝓝 y, J z = 0 → q z = 0) :
    ∃ s : E → E, AnalyticAt ℂ s 0 ∧ s 0 = y ∧
      (∃ V ∈ 𝓝 (0 : E), InjOn s V) ∧
      ∀ᶠ z in 𝓝 (0 : E), fderiv ℂ q y z = 0 → J (s z) = 0 := by
  let L := fderiv ℂ q y
  obtain ⟨u,hu⟩ := normalize hn
  obtain ⟨s,hs,h0,_,hi,he⟩ := straighten hq hq.differentiableAt.hasFDerivAt u hu
  refine ⟨s,hs,h0,hi,?_⟩
  let B := fun p : E × ℂ => p.1 + p.2 • u
  have hB : AnalyticAt ℂ B (0,0) := analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)
  have hB0 : B (0,0) = 0 := by simp [B]
  have hsb : AnalyticAt ℂ (s ∘ B) (0,0) :=
    (show AnalyticAt ℂ s (B (0,0)) by rwa [hB0]).comp hB
  have hsb0 : (s ∘ B) (0,0) = y := by rw [Function.comp_apply,hB0,h0]
  let F := J ∘ s ∘ B
  have hF : AnalyticAt ℂ F (0,0) :=
    (show AnalyticAt ℂ J ((s ∘ B) (0,0)) by rwa [hsb0]).comp hsb
  have hF0 : F (0,0) = 0 := by unfold F; rw [Function.comp_apply,hsb0,hj0]
  have htest : ∀ᶠ p in 𝓝 ((0 : E),(0 : ℂ)), F p = 0 → L p.1 + p.2 = 0 := by
    have t : Tendsto B (𝓝 (0,0)) (𝓝 0) := by simpa only [hB0] using hB.continuousAt.tendsto
    have w : Tendsto (s ∘ B) (𝓝 (0,0)) (𝓝 y) := by rw [← hsb0]; exact hsb.continuousAt
    filter_upwards [t.eventually he,w.eventually hsub] with p hp hsp
    intro hz
    have hqp : q (s (B p)) = 0 := hsp hz
    rw [hqp,hq0,sub_zero] at hp
    simpa only [B,map_add,map_smul,hu,smul_eq_mul,mul_one,L] using hp.symm
  have hiso : ∀ᶠ t in 𝓝[≠] (0 : ℂ), F (0,t) ≠ 0 := by
    have h : Tendsto (fun t : ℂ => ((0 : E),t)) (𝓝 0) (𝓝 (0,0)) :=
      continuousAt_const.prodMk_nhds continuousAt_id
    filter_upwards [(h.eventually htest).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht hne
    intro hzt
    exact (show t ≠ 0 from hne) (by simpa only [map_zero,zero_add] using ht hzt)
  filter_upwards [analytic_zero_persistence hF hF0 hiso
    (U := {p | F p = 0 → L p.1 + p.2 = 0}) htest] with z hz
  intro hL
  obtain ⟨t,ht,hzt⟩ := hz
  have ht0 : t = 0 := by simpa only [L,hL,zero_add] using ht hzt
  simpa only [F,Function.comp_apply,B,ht0,zero_smul,add_zero] using hzt

/-- An injective map cannot have zero differential on a complex
hypersurface of positive dimension. -/
theorem exclude_total_ramification {y : E} {f : E → F} {U : Set E}
    (hu : U ∈ 𝓝 y) (hi : InjOn f U) (ha : AnalyticAt ℂ f y)
    (dim : 1 < Module.finrank ℂ E)
    {J q : E → ℂ} (hj : AnalyticAt ℂ J y)
    (hj0 : J y = 0) (hq : AnalyticAt ℂ q y) (hq0 : q y = 0)
    (hn : fderiv ℂ q y ≠ 0)
    (hsub : ∀ᶠ z in 𝓝 y, J z = 0 → q z = 0 ∧ fderiv ℂ f z = 0) :
    False := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  obtain ⟨s,hs,h0,⟨V,hV,hsi⟩,he⟩ := full_hypersurface hj hj0 hq hq0 hn
    (hsub.mono fun _ h hz => (h hz).1)
  let A := LinearMap.ker (fderiv ℂ q y).toLinearMap
  have hm := dimension_kernel hn
  have hpos : 0 < Module.finrank ℂ A := by unfold A; omega
  let _ : Nontrivial A := Module.finrank_pos_iff.mp hpos
  obtain ⟨v,hv⟩ := exists_ne (0 : A)
  let b := fun t : ℂ => t • (v : E)
  have b0 : b 0 = 0 := zero_smul _ _
  have ab (t : ℂ) : AnalyticAt ℂ b t := analyticAt_id.smul analyticAt_const
  have tb : Tendsto b (𝓝 0) (𝓝 0) := by simpa only [b0] using (ab 0).continuousAt.tendsto
  let c := s ∘ b
  have tc : Tendsto c (𝓝 0) (𝓝 y) := by rw [← h0]; exact hs.continuousAt.tendsto.comp tb
  have near : ∀ᶠ t in 𝓝 (0 : ℂ), b t ∈ V ∧ c t ∈ U ∧ HasDerivAt (f ∘ c) 0 t := by
    filter_upwards [tb hV,tc hu,tb.eventually he,tb.eventually hs.eventually_analyticAt,
      tc.eventually ha.eventually_analyticAt,tc.eventually hsub] with t hv' ht hh hst hft hzt
    refine ⟨hv',ht,?_⟩
    have hz : J (c t) = 0 := hh (by
      unfold b
      rw [map_smul,show fderiv ℂ q y v = 0 from v.property,smul_zero])
    have d : DifferentiableAt ℂ c t := (hst.comp (ab t)).differentiableAt
    have h := hft.differentiableAt.hasFDerivAt.comp_hasDerivAt t d.hasDerivAt
    rw [(hzt hz).2,zero_apply] at h
    exact h
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨t,ht,htn⟩ : ∃ t ∈ ball (0 : ℂ) r, t ≠ 0 := by
    have hh : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ ball (0 : ℂ) r ∧ t ≠ 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr),self_mem_nhdsWithin]
        with t h h'
      exact ⟨h,h'⟩
    exact hh.exists
  have ez : f (c t) = f (c 0) := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) r).isPreconnected
    (fun z h => (hr' h).2.2.differentiableAt.differentiableWithinAt)
    (fun z h => (hr' h).2.2.deriv) ht (Metric.mem_ball_self hr)
  have ev : b t = b 0 := hsi (hr' ht).1 near.self_of_nhds.1
    (hi (hr' ht).2.1 near.self_of_nhds.2.1 ez)
  rw [b0] at ev
  exact hv (Subtype.ext ((smul_eq_zero.mp ev).resolve_left htn))

end RegularInjection
end ComplexFiberBundle.Analysis.ComplexAnalysis
end
