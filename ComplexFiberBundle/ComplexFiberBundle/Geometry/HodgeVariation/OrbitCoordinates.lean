import ComplexFiberBundle.Geometry.HodgeVariation.LocalOrbitInverse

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


/-- Invert the projection of a parametrized equation locus. The graph
identity is needed only to recover the normal coordinate of a solution. -/
theorem inverse_on_graph {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X × Y → Y} {ψ : X → Y} {r : X → X × Y}
    (hu : ∀ᶠ p in 𝓝 0, T p = 0 → p.2 = ψ p.1)
    (ho : r 0 = 0) (hs : ContDiffAt ℝ 1 r 0)
    (hd : HasFDerivAt r (ContinuousLinearMap.inl ℝ X Y) 0)
    (hz : ∀ᶠ x in 𝓝 0, T (r x) = 0) :
    ∃ c : X × Y → X, c 0 = 0 ∧ ContDiffAt ℝ 1 c 0 ∧
      HasFDerivAt c (ContinuousLinearMap.fst ℝ X Y) 0 ∧
      (∀ᶠ x in 𝓝 0, c (r x) = x ∧ T (r x) = 0) ∧
      ∀ᶠ p in 𝓝 0, T p = 0 → p = r (c p) := by
  let f := fun x => (r x).1
  have hf : f 0 = 0 := congrArg Prod.fst ho
  have df : HasFDerivAt f (ContinuousLinearMap.id ℝ X) 0 := hd.fst
  obtain ⟨g,hg,sg,dg,hl,hr⟩ := inverse_at_zero hf hs.fst df
  let c := fun p : X × Y => g p.1
  have hc : ContDiffAt ℝ 1 c 0 :=
    sg.comp (f := (Prod.fst : X × Y → X)) 0 contDiffAt_fst
  have dc : HasFDerivAt c (ContinuousLinearMap.fst ℝ X Y) 0 :=
    dg.comp (f := (Prod.fst : X × Y → X)) 0 hasFDerivAt_fst
  refine ⟨c,hg,hc,dc,hl.and hz,?_⟩
  have ht : Tendsto (Prod.fst : X × Y → X) (𝓝 0) (𝓝 0) := continuousAt_fst
  have ht' : Tendsto c (𝓝 0) (𝓝 0) := by
    have he : c 0 = 0 := hg
    simpa only [ContinuousAt,he] using hc.continuousAt
  have ht'' : Tendsto r (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,ho] using hs.continuousAt
  filter_upwards [ht.eventually hr,hu,ht'.eventually hz,
    (ht''.comp ht').eventually hu] with p hp hpu hq hqu
  intro he
  have he' : (r (c p)).1 = p.1 := hp
  have hq' : (r (c p)).2 = ψ (r (c p)).1 := hqu hq
  exact Prod.ext he'.symm ((hpu he).trans ((congrArg ψ he').symm.trans hq'.symm))

omit [CompleteSpace G] [CompleteSpace H] [CompleteSpace N] [CompleteSpace P] in
theorem Action.orbit_preserves (a : Action F F₁ j A) {φ : H → P} (ho : φ 0 = 0)
    (hs : ContinuousAt φ 0) (hz : ∀ᶠ y in 𝓝 0, F₁ (y,φ y) = 0) :
    ∀ᶠ x in 𝓝 0, F (orbit A φ x) = 0 := by
  let i := fun x : G × H => (x.1,x.2,φ x.2)
  have hi : ContinuousAt i 0 :=
    continuousAt_fst.prodMk (continuousAt_snd.prodMk
      (hs.comp (f := (Prod.snd : G × H → H)) continuousAt_snd))
  have hi' : Tendsto i (𝓝 0) (𝓝 0) := by
    have he : i 0 = 0 := by simp [i,ho]
    simpa only [ContinuousAt,he] using hi
  have ht : Tendsto (Prod.snd : G × H → H) (𝓝 0) (𝓝 0) := continuousAt_snd
  filter_upwards [hi'.eventually a.preserves,ht.eventually hz] with x ha hx
  exact ha hx

/-- The inverse of the orbit chart, extended to the ambient Banach space by
discarding the normal component. The two inverse identities are local and the
ambient one is asserted only on the low-regularity equation locus. -/
theorem orbit_coordinates (h : Levels F F₁ j) (a : Action F F₁ j A) :
    ∃ (φ : H → P) (coord : (G × H) × N → G × H),
      (φ 0 = 0 ∧ ContDiffAt ℂ 1 φ 0 ∧ HasFDerivAt φ (0 : H →L[ℂ] P) 0 ∧
        (∀ᶠ y in 𝓝 0, F₁ (y,φ y) = 0) ∧ ∀ᶠ p in 𝓝 0, F₁ p = 0 → p.2 = φ p.1) ∧
      coord 0 = 0 ∧ ContDiffAt ℝ 1 coord 0 ∧
      HasFDerivAt coord (ContinuousLinearMap.fst ℝ (G × H) N) 0 ∧
      (∀ᶠ x in 𝓝 0, coord (orbit A φ x) = x ∧ F (orbit A φ x) = 0) ∧
      ∀ᶠ p in 𝓝 0, F p = 0 → p = orbit A φ (coord p) := by
  obtain ⟨ψ,φ,hψ,hφ,_⟩ := two_graphs h
  obtain ⟨ho,hs,hd⟩ := a.deriv_action hφ.1 hφ.2.1 hφ.2.2.1
  have hz := a.orbit_preserves hφ.1 hφ.2.1.continuousAt hφ.2.2.2.1
  obtain ⟨c,hc,sc,dc,hl,hr⟩ := inverse_on_graph hψ.2.2.2.2 ho hs hd hz
  exact ⟨φ,c,hφ,hc,sc,dc,hl,hr⟩

/-- The transverse label is a real C¹ map in ambient coordinates. At the
center its differential is exactly the projection onto the slice factor. -/
theorem orbit_label (h : Levels F F₁ j) (a : Action F F₁ j A) :
    ∃ (φ : H → P) (label : (G × H) × N → H),
      (φ 0 = 0 ∧ ContDiffAt ℂ 1 φ 0 ∧ HasFDerivAt φ (0 : H →L[ℂ] P) 0 ∧
        (∀ᶠ y in 𝓝 0, F₁ (y,φ y) = 0) ∧ ∀ᶠ p in 𝓝 0, F₁ p = 0 → p.2 = φ p.1) ∧
      label 0 = 0 ∧ ContDiffAt ℝ 1 label 0 ∧
      HasFDerivAt label ((ContinuousLinearMap.snd ℝ G H).comp
        (ContinuousLinearMap.fst ℝ (G × H) N)) 0 ∧
      (∀ᶠ x in 𝓝 0, label (orbit A φ x) = x.2 ∧ F (orbit A φ x) = 0) ∧
      ∀ᶠ p in 𝓝 0, F p = 0 → ∃ g, p = orbit A φ (g,label p) := by
  obtain ⟨φ,c,hφ,hc,sc,dc,hl,hr⟩ := orbit_coordinates h a
  refine ⟨φ,fun p => (c p).2,hφ,congrArg Prod.snd hc,sc.snd,dc.snd,?_,?_⟩
  · filter_upwards [hl] with x hx
    exact ⟨congrArg Prod.snd hx.1,hx.2⟩
  · filter_upwards [hr] with p hp
    exact fun he => ⟨(c p).1,hp he⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TwoLevelSlice
end
