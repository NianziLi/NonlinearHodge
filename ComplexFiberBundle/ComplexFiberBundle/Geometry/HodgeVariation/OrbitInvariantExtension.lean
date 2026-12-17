import ComplexFiberBundle.Geometry.HodgeVariation.OrbitCoordinates

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TwoLevelSlice
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {G H N P : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
    {F : (G × H) × N → N} {F₁ : H × P → P} {j : P →L[ℂ] N}
    {A : G × (H × P) → (G × H) × N}


/-- Invariance is required only on the more regular solutions where
the action is defined. The derivative drops the orbit and normal factors. -/
theorem invariant_extension_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (h : Levels F F₁ j) (a : Action F F₁ j A) (f : (G × H) × N → V)
    (hf : ∀ᶠ p : G × (H × P) in 𝓝 0, F₁ p.2 = 0 → f (A p) = f ((0,p.2.1),j p.2.2))
    {D : H × P →L[ℂ] V} (hd : HasFDerivAt (fun x : H × P => f ((0,x.1),j x.2)) D 0) :
    ∃ g : (G × H) × N → V,
      HasFDerivAt g ((D.comp (ContinuousLinearMap.inl ℂ H P)).comp
        ((ContinuousLinearMap.snd ℂ G H).comp (ContinuousLinearMap.fst ℂ (G × H) N))) 0 ∧
      ∀ᶠ p in 𝓝 0, F p = 0 → g p = f p := by
  obtain ⟨φ,c,hφ,hc,_,dc,_,hr⟩ := orbit_coordinates h a
  have dc' : HasFDerivAt c (ContinuousLinearMap.fst ℂ (G × H) N) 0 :=
    hasFDerivAt_of_restrictScalars ℝ dc rfl
  let s := fun y : H => (y,φ y)
  have ds : HasFDerivAt s (ContinuousLinearMap.inl ℂ H P) (c 0).2 := by
    rw [hc]
    exact (hasFDerivAt_id (𝕜 := ℂ) (0 : H)).prodMk hφ.2.2.1
  let r := fun p => s (c p).2
  have dr := ds.comp (f := fun p => (c p).2) 0 dc'.snd
  have hr₀ : r 0 = 0 := by simp [r,s,hc,hφ.1]
  let t := fun x : H × P => f ((0,x.1),j x.2)
  have dt : HasFDerivAt t D (r 0) := by rw [hr₀]; exact hd
  refine ⟨t ∘ r,dt.comp (f := r) 0 dr,?_⟩
  let i := fun p => ((c p).1,r p)
  have hi : ContinuousAt i 0 := dc'.continuousAt.fst.prodMk dr.continuousAt
  have hi' : Tendsto i (𝓝 0) (𝓝 0) := by
    have he : i 0 = 0 := by simp [i,hr₀,hc]
    simpa only [ContinuousAt,he] using hi
  have ht : Tendsto (fun p => (c p).2) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,hc,Prod.snd_zero] using dc'.continuousAt.snd
  filter_upwards [hr,hi'.eventually hf,ht.eventually hφ.2.2.2.1] with p hp he hz
  intro eq
  exact (he hz).symm.trans (congrArg f (hp eq).symm)

theorem invariant_extension {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (h : Levels F F₁ j) (a : Action F F₁ j A) (f : (G × H) × N → V)
    (hf : ∀ᶠ p : G × (H × P) in 𝓝 0, F₁ p.2 = 0 → f (A p) = f ((0,p.2.1),j p.2.2))
    (hd : DifferentiableAt ℂ (fun x : H × P => f ((0,x.1),j x.2)) 0) :
    ∃ g : (G × H) × N → V, DifferentiableAt ℂ g 0 ∧
      ∀ᶠ p in 𝓝 0, F p = 0 → g p = f p := by
  obtain ⟨g,dg,he⟩ := invariant_extension_deriv h a f hf hd.hasFDerivAt
  exact ⟨g,dg.differentiableAt,he⟩

/-- On the low equation locus the transverse derivative completely
determines a derivative within the locus. -/
theorem invariant_deriv_within {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (h : Levels F F₁ j) (a : Action F F₁ j A) (f : (G × H) × N → V)
    (hf : ∀ᶠ p : G × (H × P) in 𝓝 0, F₁ p.2 = 0 → f (A p) = f ((0,p.2.1),j p.2.2))
    {D : H × P →L[ℂ] V} (hd : HasFDerivAt (fun x : H × P => f ((0,x.1),j x.2)) D 0) :
    HasFDerivWithinAt f ((D.comp (ContinuousLinearMap.inl ℂ H P)).comp
      ((ContinuousLinearMap.snd ℂ G H).comp (ContinuousLinearMap.fst ℂ (G × H) N)))
      {p | F p = 0} 0 := by
  obtain ⟨g,dg,he⟩ := invariant_extension_deriv h a f hf hd
  apply dg.hasFDerivWithinAt.congr_of_eventuallyEq _ (he.self_of_nhds h.low.center).symm
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with p hp hp'
  exact (hp hp').symm

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TwoLevelSlice
end
