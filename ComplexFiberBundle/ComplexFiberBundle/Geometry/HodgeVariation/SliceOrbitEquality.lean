import ComplexFiberBundle.Geometry.HodgeVariation.OrbitTranslate

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E G H P : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    {U : G →L[ℂ] E} {j : P →L[ℂ] E} {T : H →L[ℂ] P}
    {a : G × P → E} {s : H → P}
variable {X M Γ : Type*} [Zero M] [Group Γ] [Finite Γ]
    {f : P → M}

/-- Two sufficiently small graph parameters label the same class exactly
when one is translated to the other by the finite stabilizer. -/
theorem slice_orbit_eq_of_maps
    (ρ : Γ →* (H ≃L[ℂ] H)) (τ : Γ → P → P)
    (hi : Function.Injective U) (hc : IsClosed (range U))
    (htr : ∀ h, j (T h) ∈ range U → h = 0)
    (ha : a 0 = 0) (sa : ContDiffAt ℝ 1 a 0)
    (da : ∀ g x, fderiv ℝ a 0 (g,x) = U g + j x)
    (hso : s 0 = 0) (ss : ContDiffAt ℂ 1 s 0) (ds : HasFDerivAt s T 0)
    (hsol : ∀ᶠ h in 𝓝 0, f (s h) = 0)
    (seq : ∀ γ, ∀ᶠ h in 𝓝 0, s (ρ γ h) = τ γ (s h))
    (π : P → X)
    (hπ : ∀ γ, ∀ᶠ y in 𝓝 0, f y = 0 → π (τ γ y) = π y)
    (hnear : ∀ V ∈ 𝓝 (0 : G), ∀ᶠ v : P × P in 𝓝 0,
      f v.1 = 0 → f v.2 = 0 → π v.1 = π v.2 →
        ∃ γ g, g ∈ V ∧ a (g,τ γ v.1) = a (0,v.2)) :
    ∀ᶠ h : H × H in 𝓝 0,
      π (s h.1) = π (s h.2) ↔ ∃ γ, ρ γ h.1 = h.2 := by
  obtain ⟨W,hW,hI⟩ := translate_inj hi hc htr ha sa da hso ss ds
  rw [show (0 : G × H) = (0,0) from rfl,nhds_prod_eq] at hW
  obtain ⟨V,hV,Z,hZ,hsub⟩ := Filter.mem_prod_iff.mp hW
  have st : Tendsto s (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,hso] using ss.continuousAt
  have t₁ : Tendsto (Prod.fst : H × H → H) (𝓝 0) (𝓝 0) := continuousAt_fst
  have t₂ : Tendsto (Prod.snd : H × H → H) (𝓝 0) (𝓝 0) := continuousAt_snd
  have tst : Tendsto (fun z : H × H => (s z.1,s z.2)) (𝓝 0) (𝓝 0) :=
    (st.comp t₁).prodMk_nhds (st.comp t₂)
  have hs₁ : ∀ᶠ h in 𝓝 (0 : H), ∀ γ, ρ γ h ∈ Z := by
    refine Filter.eventually_all.mpr fun γ => ?_
    have ht : Tendsto (ρ γ) (𝓝 0) (𝓝 0) := by
      simpa only [ContinuousAt,map_zero] using ((ρ γ).continuous.continuousAt (x := 0))
    exact ht.eventually hZ
  filter_upwards [t₁.eventually hsol,t₂.eventually hsol,t₁.eventually hs₁,t₂.eventually hZ,
    t₁.eventually (Filter.eventually_all.mpr seq),
    (st.comp t₁).eventually (Filter.eventually_all.mpr hπ),
    tst.eventually (hnear V hV)] with z hz₁ hz₂ hz₃ hz₄ hseq hπ' he
  constructor
  · intro h
    obtain ⟨γ,g,hg,heq⟩ := he hz₁ hz₂ h
    have hw : (g,ρ γ z.1) ∈ W := hsub ⟨hg,hz₃ γ⟩
    have hw' : ((0 : G),z.2) ∈ W := hsub ⟨mem_of_mem_nhds hV,hz₄⟩
    have hu : a (g,s (ρ γ z.1)) = a (0,s z.2) := by
      rw [hseq γ]
      exact heq
    exact ⟨γ,congrArg Prod.snd (hI hw hw' hu)⟩
  · rintro ⟨γ,hγ⟩
    rw [← hγ,hseq γ]
    exact (hπ' γ hz₁).symm

/-- Continuous linear stabilizer actions in the high model are a special case. -/
theorem slice_orbit_eq
    (ρ : Γ →* (H ≃L[ℂ] H)) (τ : Γ →* (P ≃L[ℂ] P))
    (hi : Function.Injective U) (hc : IsClosed (range U))
    (htr : ∀ h, j (T h) ∈ range U → h = 0)
    (ha : a 0 = 0) (sa : ContDiffAt ℝ 1 a 0)
    (da : ∀ g x, fderiv ℝ a 0 (g,x) = U g + j x)
    (hso : s 0 = 0) (ss : ContDiffAt ℂ 1 s 0) (ds : HasFDerivAt s T 0)
    (hsol : ∀ᶠ h in 𝓝 0, f (s h) = 0)
    (seq : ∀ γ, ∀ᶠ h in 𝓝 0, s (ρ γ h) = τ γ (s h))
    (π : P → X)
    (hπ : ∀ γ, ∀ᶠ y in 𝓝 0, f y = 0 → π (τ γ y) = π y)
    (hnear : ∀ V ∈ 𝓝 (0 : G), ∀ᶠ v : P × P in 𝓝 0,
      f v.1 = 0 → f v.2 = 0 → π v.1 = π v.2 →
        ∃ γ g, g ∈ V ∧ a (g,τ γ v.1) = a (0,v.2)) :
    ∀ᶠ h : H × H in 𝓝 0,
      π (s h.1) = π (s h.2) ↔ ∃ γ, ρ γ h.1 = h.2 :=
  slice_orbit_eq_of_maps ρ (fun γ => τ γ) hi hc htr ha sa da hso ss ds hsol seq π hπ hnear

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
