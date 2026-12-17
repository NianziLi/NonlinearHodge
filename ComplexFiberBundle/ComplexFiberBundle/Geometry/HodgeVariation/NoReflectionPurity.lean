import ComplexFiberBundle.Geometry.HodgeVariation.FiniteIdentityGerm

noncomputable section
open Set Filter Module
open scoped Topology ContDiff Classical
open ComplexFiberBundle.Analysis.ComplexAnalysis
open ComplexFiberBundle.Analysis.ComplexAnalysis.RegularInjection

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

variable {Γ : Type} [Group Γ] [Finite Γ]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem remove_isolated_zero {J : ℂ × ℂ → ℂ} (ha : AnalyticAt ℂ J 0)
    (hn : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), z ≠ 0 → J z ≠ 0) : J 0 ≠ 0 := by
  intro hz
  have hh : ∀ᶠ z in 𝓝[≠] (0 : ℂ), J (0,z) ≠ 0 := by
    have hc : ContinuousAt (fun z : ℂ => ((0 : ℂ),z)) 0 :=
      continuousAt_const.prodMk continuousAt_id
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [hc.eventually hn] with z h hne
    exact h (fun he => hne (congrArg Prod.snd he))
  have hp := analytic_zero_persistence (x := (0 : ℂ)) ha hz hh
    (U := {z | z ≠ 0 → J z ≠ 0}) hn
  obtain ⟨y,⟨z,hg,hj⟩,hy⟩ := ((hp.filter_mono (nhdsWithin_le_nhds
    (s := {(0 : ℂ)}ᶜ))).and eventually_mem_nhdsWithin).exists
  exact hg (fun h => hy (congrArg Prod.fst h)) hj

/-- The Jacobian is nonzero at the center if the map is locally injective
at the image of every nearby nonzero point of one complex two-plane. -/
theorem plane_test {f : E → F} {x : E} (hd : finrank ℂ E = finrank ℂ F)
    (ha : AnalyticAt ℂ f x) (L : (ℂ × ℂ) →L[ℂ] E)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), z ≠ 0 → ∃ V ∈ 𝓝 (L z + x), InjOn f V) :
    Function.Injective (fderiv ℂ f x) := by
  obtain ⟨J,hJ,he⟩ := jacobian_equation (f := f) hd
  let p z := L z + x
  have hp : p 0 = x := by simp [p]
  have hap : AnalyticAt ℂ p 0 := (L.analyticAt _).add analyticAt_const
  have hf : AnalyticAt ℂ f (p 0) := by rwa [hp]
  have hid : J (p 0) ≠ 0 := by
    apply remove_isolated_zero (J := J ∘ p) ((hJ _ hf).comp hap)
    filter_upwards [h,hap.continuousAt.eventually hf.eventually_analyticAt] with z hz hfa
    intro hne
    obtain ⟨V,hV,hi⟩ := hz hne
    exact (he _).mpr (injective_derivative hd hfa hV hi)
  exact (he x).mp (hp ▸ hid)

/-- A finite collection of germs with no pseudoreflections cannot
produce branching into a smooth target of equal dimension. -/
theorem no_branch {f : E → F} {x : E} (hd : finrank ℂ E = finrank ℂ F)
    (hf : AnalyticAt ℂ f x) {U : Set E} (hu : U ∈ 𝓝 x)
    (a : Γ → E → E) (ha : ∀ g, AnalyticAt ℂ (a g) x)
    (hone : a 1 =ᶠ[𝓝 x] id)
    (hmul : ∀ h k, a (h * k) =ᶠ[𝓝 x] a h ∘ a k)
    (horb : ∀ y ∈ U, ∀ z ∈ U, f y = f z → ∃ g, a g y = z)
    (hr : ∀ g, a g x = x → NoReflection (fderiv ℂ (a g) x)) :
    Function.Injective (fderiv ℂ f x) := by
  let I := {g : Γ // a g x = x ∧ fderiv ℂ (a g) x ≠ ContinuousLinearMap.id ℂ E}
  let A := fun i : I => fderiv ℂ (a i.val) x - ContinuousLinearMap.id ℂ E
  obtain ⟨L,hL⟩ := common_plane A (fun i => sub_ne_zero.mpr i.property.2)
    (fun i => hr i.val i.property.1)
  let p z := L z + x
  have hp : p 0 = x := by simp [p]
  have hap : AnalyticAt ℂ p 0 := (L.analyticAt _).add analyticAt_const
  have ht : Tendsto p (𝓝 0) (𝓝 x) := by rw [← hp]; exact hap.continuousAt
  have free (g : Γ) :
      ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), z ≠ 0 → a g (p z) = p z → a g =ᶠ[𝓝 (p z)] id := by
    by_cases hg : a g x = x
    · by_cases hdg : fderiv ℂ (a g) x = ContinuousLinearMap.id ℂ E
      · have h := finite_flat a ha hone hmul hg hdg
        filter_upwards [ht.eventually h.eventually_nhds] with z hz using fun _ _ => hz
      let i : I := ⟨g,hg,hdg⟩
      let q y := a g y - y
      have hqa : AnalyticAt ℂ q (p 0) := by
        rw [hp]
        exact (ha g).sub analyticAt_id
      have hqd : HasFDerivAt q (A i) (p 0) := by
        rw [hp]
        exact (ha g).differentiableAt.hasFDerivAt.sub (hasFDerivAt_id x)
      have dp : HasFDerivAt p L 0 := L.hasFDerivAt.add_const x
      have hq : Function.Injective (fderiv ℂ (q ∘ p) 0) := by
        rw [(hqd.comp 0 dp).fderiv]
        exact hL i
      obtain ⟨V,hV,hi⟩ := local_injection (hqa.comp hap) hq
      filter_upwards [hV] with z hz
      intro hne he
      exfalso
      apply hne
      apply hi hz (mem_of_mem_nhds hV)
      simp only [Function.comp_apply,q,he,hp,hg,sub_self]
    · have h : ∀ᶠ y in 𝓝 x, a g y ≠ y := by
        have hc := ((ha g).continuousAt.sub continuousAt_id)
        filter_upwards [hc.eventually (eventually_ne_nhds (sub_ne_zero.mpr hg))] with y hy
        exact sub_ne_zero.mp hy
      filter_upwards [ht.eventually h] with z hz using fun _ h => (hz h).elim
  apply plane_test hd hf L
  have hc : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), ∀ g, ContinuousAt (a g) (p z) :=
    eventually_all.mpr (fun g => ht.eventually
      ((ha g).eventually_analyticAt.mono fun _ h => h.continuousAt))
  filter_upwards [eventually_all.mpr free,hc,ht.eventually ((show ∀ᶠ y in 𝓝 x, y ∈ U from hu).eventually_nhds)]
    with z hfre hcont hU
  intro hne
  exact free_injective hU hcont (fun g => hfre g hne) horb

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
end
