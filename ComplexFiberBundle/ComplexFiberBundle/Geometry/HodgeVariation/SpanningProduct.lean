import ComplexFiberBundle.Geometry.HodgeVariation.TransverseSubspace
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


variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {X : Type*} {q : X} {R : Y → X → Prop} {O : Set Y}

/-- The finite directions and orbit velocities are required only to
span densely at low regularity. The graph in the high space is a
section of the original equation along a normal right inverse. -/
theorem product_from_density (I : E →L[ℂ] Y) (L : Y →L[ℂ] E)
    (hl : Function.LeftInverse L I) (ht : range (I.comp U) = closure O)
    (hs : Function.Surjective D) (hi : Function.Injective U)
    (hd : ∀ z, D z = 0 → z ∈ closure (range (U.coprod (j.comp T))))
    (hK : Function.Surjective K) (hT : ∀ h, K (T h) = 0)
    {F : E → N} (hf : F 0 = 0) (sf : ContDiffAt ℂ 1 F 0) (df : HasFDerivAt F D 0)
    {f : P → M} (hf' : f 0 = 0) (sf' : ContDiffAt ℂ 1 f 0) (df' : HasFDerivAt f K 0)
    {a : G × P → E} (ha : a 0 = 0) (sa : ContDiffAt ℝ 1 a 0)
    (da : ∀ g x, fderiv ℝ a 0 (g,x) = U g + j x)
    (hz : ∀ᶠ x in 𝓝 0, f x.2 = 0 → F (a x) = 0)
    (hr : ∀ᶠ y in 𝓝 0, ∀ x, R y x → I (L y) = y ∧ F (L y) = 0)
    (π : P → X) (hπ : π 0 = q)
    (hq : ∀ᶠ z in 𝓝 0, f z.2 = 0 → ∀ x, R (I (a z)) x → π z.2 = x) :
    ∃ (d : ℕ) (b : (Fin d → ℂ) →L[ℂ] H) (s : (Fin d → ℂ) → P),
      s 0 = 0 ∧ ContDiffAt ℂ 1 s 0 ∧ HasFDerivAt s (T.comp b) 0 ∧
      (∀ᶠ h in 𝓝 0, f (s h) = 0) ∧
      (∀ h, j (T (b h)) ∈ range U → h = 0) ∧
      ∃ (C : LocalProduct O R q) (u : (Fin C.d → ℂ) ≃L[ℂ] (Fin d → ℂ)),
        ∀ y, C.label y = π (s (u y)) := by
  obtain ⟨d,b,htr,hsp⟩ := transverse_subspace U (j.comp T)
  let V := j.comp (T.comp b)
  obtain ⟨s,hso,ss,ds,hsol,_⟩ := integrate_subspace (T := T.comp b) hK
    (fun h => hT (b h)) hf' sf' df'
  let t := fun v : G × (Fin d → ℂ) => (v.1,s v.2)
  have ht' : Tendsto t (𝓝 0) (𝓝 0) := by
    have he : t 0 = 0 := by simp [t,hso]
    have hh : ContinuousAt t 0 := continuousAt_fst.prodMk
      (ss.continuousAt.comp (f := (Prod.snd : G × (Fin d → ℂ) → (Fin d → ℂ))) continuousAt_snd)
    simpa only [ContinuousAt,he] using hh
  have hu : Tendsto (Prod.snd : G × (Fin d → ℂ) → (Fin d → ℂ)) (𝓝 0) (𝓝 0) := continuousAt_snd
  obtain ⟨ho,sr,dr⟩ := derive_translate (V := V) ha sa da hso ss ds (fun _ => rfl)
  have heq : ∀ᶠ v in 𝓝 0, F (a (t v)) = 0 := by
    filter_upwards [ht'.eventually hz,hu.eventually hsol] with v h h'
    exact h h'
  have hzero (v : G × (Fin d → ℂ)) : D (U v.1 + V v.2) = 0 := by
    have hd' : HasFDerivAt F (D.restrictScalars ℝ) (a (t 0)) := by
      rw [show a (t 0) = 0 from ho]
      exact df.restrictScalars ℝ
    have de := hd'.comp (f := a ∘ t) 0 dr
    have he : F ∘ (a ∘ t) =ᶠ[𝓝 0] fun _ => 0 := heq
    exact DFunLike.congr_fun (de.unique
      ((hasFDerivAt_const (𝕜 := ℝ) (0 : N) (0 : G × (Fin d → ℂ))).congr_of_eventuallyEq he)) v
  have hclosed : IsClosed (range U) := by
    have h : range U = I ⁻¹' range (I.comp U) := by
      ext z
      constructor
      · rintro ⟨g,rfl⟩
        exact ⟨g,rfl⟩
      · rintro ⟨g,hg⟩
        exact ⟨g,hl.injective hg⟩
    rw [h,ht]
    exact isClosed_closure.preimage I.continuous
  obtain ⟨e,he,hD⟩ := split_kernel D U V hs hi hclosed
    (fun g => by simpa only [map_zero,add_zero] using hzero (g,0))
    (fun h => by simpa only [map_zero,zero_add] using hzero (0,h))
    htr _ hd (by
      rintro _ ⟨⟨g,h⟩,rfl⟩
      obtain ⟨g',h',h'₁⟩ := hsp h
      refine ⟨g+g',h',?_⟩
      change U (g+g') + (j.comp T) (b h') = U g + (j.comp T) h
      rw [map_add,add_assoc,h'₁])
  refine ⟨d,b,s,hso,ss,ds,hsol,htr,?_⟩
  apply product_of_regular_solution I L e hl _ (B := U.coprod V) he hD hf sf df ho sr dr
    heq hr (π ∘ s) (by simp [hso,hπ])
  · filter_upwards [ht'.eventually hq,hu.eventually hsol] with v h h'
    exact h h'
  · change range (fun g : G => I (U g + V 0)) = closure O
    simp only [map_zero,add_zero]
    exact ht

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
