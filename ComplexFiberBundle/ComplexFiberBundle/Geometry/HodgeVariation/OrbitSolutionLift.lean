import ComplexFiberBundle.Geometry.HodgeVariation.OrbitInvariantExtension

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


/-- Lift a low-regularity solution to a symmetry and a high-regularity
solution. Every ambient point goes to a high-regularity solution near zero.
Only the high component of the lift will enter the transverse derivative. -/
theorem orbit_lift (h : Levels F F₁ j) (a : Action F F₁ j A) :
    ∃ l : (G × H) × N → G × (H × P), l 0 = 0 ∧ ContinuousAt l 0 ∧
      HasFDerivAt (fun p => (l p).2)
        ((ContinuousLinearMap.inl ℂ H P).comp
          ((ContinuousLinearMap.snd ℂ G H).comp (ContinuousLinearMap.fst ℂ (G × H) N))) 0 ∧
      ∀ᶠ p in 𝓝 0, F₁ (l p).2 = 0 ∧ (F p = 0 → p = A (l p)) := by
  obtain ⟨φ,c,hφ,hc,_,dc,_,hr⟩ := orbit_coordinates h a
  have dc' : HasFDerivAt c (ContinuousLinearMap.fst ℂ (G × H) N) 0 :=
    hasFDerivAt_of_restrictScalars ℝ dc rfl
  let s := fun y : H => (y,φ y)
  have ds : HasFDerivAt s (ContinuousLinearMap.inl ℂ H P) (c 0).2 := by
    rw [hc]
    exact (hasFDerivAt_id (𝕜 := ℂ) (0 : H)).prodMk hφ.2.2.1
  have dr := ds.comp (f := fun p => (c p).2) 0 dc'.snd
  let l := fun p => ((c p).1,s (c p).2)
  have hl : l 0 = 0 := by simp [l,s,hc,hφ.1]
  have ht : Tendsto (fun p => (c p).2) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,hc,Prod.snd_zero] using dc'.continuousAt.snd
  exact ⟨l,hl,dc'.continuousAt.fst.prodMk dr.continuousAt,dr,
    (ht.eventually hφ.2.2.2.1).and hr⟩

/-- A test function need only be differentiated along the high equation.
Its values need only agree with the low function on solutions. -/
theorem extension_on_solutions {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (h : Levels F F₁ j) (a : Action F F₁ j A) (f : (G × H) × N → V)
    (t : H × P → V)
    (hf : ∀ᶠ p : G × (H × P) in 𝓝 0, F₁ p.2 = 0 → f (A p) = t p.2)
    {D : H × P →L[ℂ] V} (hd : HasFDerivWithinAt t D {x | F₁ x = 0} 0) :
    ∃ g : (G × H) × N → V,
      HasFDerivAt g (D.comp ((ContinuousLinearMap.inl ℂ H P).comp
        ((ContinuousLinearMap.snd ℂ G H).comp (ContinuousLinearMap.fst ℂ (G × H) N)))) 0 ∧
      ∀ᶠ p in 𝓝 0, F p = 0 → g p = f p := by
  obtain ⟨l,hl,cl,dl,hr⟩ := orbit_lift h a
  have ht : Tendsto l (𝓝 0) (𝓝 0) := by simpa only [ContinuousAt,hl] using cl
  have hi : ∀ᶠ p in 𝓝 0, (l p).2 ∈ {x | F₁ x = 0} := hr.mono fun _ hx => hx.1
  have he : (0 : H × P) = (l 0).2 := by rw [hl]; rfl
  refine ⟨_,hd.comp_hasFDerivAt_of_eq 0 dl hi he,?_⟩
  filter_upwards [hr,ht.eventually hf] with p hp he'
  exact fun eq => (he' hp.1).symm.trans (congrArg f (hp.2 eq).symm)

/-- A test with an auxiliary parameter, allowed to lie on a singular
subset of its ambient space. The extension is complex differentiable at
the specified center. The neighborhood identity records its domain as
well as its values. -/
theorem extension_with_parameter {W V : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (h : Levels F F₁ j) (a : Action F F₁ j A) {S : Set W} (w : S)
    (f : S → (G × H) × N → Option V) (t : W × (H × P) → V)
    (hf : ∀ᶠ p : S × (G × (H × P)) in 𝓝 (w,0),
      F₁ p.2.2 = 0 → f p.1 (A p.2) = some (t (p.1.val,p.2.2)))
    {D : W × (H × P) →L[ℂ] V}
    (hd : HasFDerivWithinAt t D {x | F₁ x.2 = 0} (w.val,0)) :
    ∃ g : W × ((G × H) × N) → V,
      HasFDerivAt g (D.comp ((ContinuousLinearMap.fst ℂ W ((G × H) × N)).prod
        (((ContinuousLinearMap.inl ℂ H P).comp
          ((ContinuousLinearMap.snd ℂ G H).comp (ContinuousLinearMap.fst ℂ (G × H) N))).comp
            (ContinuousLinearMap.snd ℂ W ((G × H) × N))))) (w.val,0) ∧
      ∀ᶠ p : S × ((G × H) × N) in 𝓝 (w,0),
        F p.2 = 0 → f p.1 p.2 = some (g (p.1.val,p.2)) := by
  obtain ⟨l,hl,cl,dl,hr⟩ := orbit_lift h a
  let s := fun p : W × ((G × H) × N) => (p.1,(l p.2).2)
  have ds := hasFDerivAt_fst.prodMk (dl.comp
    (f := (Prod.snd : W × ((G × H) × N) → (G × H) × N)) (w.val,0) hasFDerivAt_snd)
  have he : (w.val,(0 : H × P)) = s (w.val,0) := by simp [s,hl]
  have ht : ContinuousAt (Prod.snd : W × ((G × H) × N) → (G × H) × N) (w.val,0) :=
    continuousAt_snd
  have hi : ∀ᶠ p in 𝓝 (w.val,0), s p ∈ {x | F₁ x.2 = 0} :=
    (ht.eventually hr).mono fun _ hx => hx.1
  refine ⟨t ∘ s,hd.comp_hasFDerivAt_of_eq (f := s) (w.val,0) ds hi he,?_⟩
  let u := fun p : S × ((G × H) × N) => (p.1,l p.2)
  have hc : ContinuousAt (Prod.snd : S × ((G × H) × N) → (G × H) × N) (w,0) :=
    continuousAt_snd
  have hu : ContinuousAt u (w,0) :=
    continuousAt_fst.prodMk
      (cl.comp (f := (Prod.snd : S × ((G × H) × N) → (G × H) × N)) hc)
  have hu' : Tendsto u (𝓝 (w,0)) (𝓝 (w,0)) := by
    have he' : u (w,0) = (w,0) := by simp [u,hl]
    simpa only [ContinuousAt,he'] using hu
  filter_upwards [hc.eventually hr,hu'.eventually hf] with p hp hq
  intro eq
  exact (congrArg (f p.1) (hp.2 eq)).trans (hq hp.1)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.TwoLevelSlice
end
