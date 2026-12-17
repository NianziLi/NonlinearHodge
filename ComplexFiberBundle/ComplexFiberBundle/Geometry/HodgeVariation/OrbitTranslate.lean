import ComplexFiberBundle.Geometry.HodgeVariation.RegularSlice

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

omit [CompleteSpace E] [CompleteSpace G] in
theorem closed_orbit_range {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {O : Set Y} (I : E →L[ℂ] Y) (L : Y →L[ℂ] E)
    (hl : Function.LeftInverse L I) (ht : range (I.comp U) = closure O) :
    IsClosed (range U) := by
  have he : range U = I ⁻¹' range (I.comp U) := by
    ext z
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨g,rfl⟩
    · rintro ⟨g,hg⟩
      exact ⟨g,hl.injective hg⟩
  rw [he,ht]
  exact isClosed_closure.preimage I.continuous

/-- Local uniqueness holds for the actual translated slice, even when the
ambient configuration space has additional normal directions. -/
theorem translate_inj
    (hi : Function.Injective U) (hc : IsClosed (range U))
    (htr : ∀ h, j (T h) ∈ range U → h = 0)
    (ha : a 0 = 0) (sa : ContDiffAt ℝ 1 a 0)
    (da : ∀ g x, fderiv ℝ a 0 (g,x) = U g + j x)
    (hso : s 0 = 0) (ss : ContDiffAt ℂ 1 s 0) (ds : HasFDerivAt s T 0) :
    ∃ W ∈ 𝓝 (0 : G × H), Set.InjOn (fun z => a (z.1,s z.2)) W := by
  let V := j.comp T
  let A := U.coprod V
  let b (x : G × H) := a (x.1,s x.2)
  have hinj : Function.Injective A := by
    rintro ⟨g,h⟩ ⟨g',h'⟩ he
    change U g + V h = U g' + V h' at he
    have hh : h - h' = 0 := by
      apply htr
      refine ⟨g' - g,?_⟩
      change U (g' - g) = V (h - h')
      rw [map_sub,map_sub,sub_eq_sub_iff_add_eq_add]
      exact he.symm.trans (add_comm _ _)
    obtain rfl : h = h' := sub_eq_zero.mp hh
    rw [hi (add_right_cancel he)]
  have hclosed := isClosed_range_coprod U V hc
  have hder := derive_translate (V := V) ha sa da hso ss ds (fun _ => rfl)
  let _ := FiniteDimensional.completeSpace ℂ H
  let _ := InnerProductSpace.rclikeToReal ℂ E
  obtain ⟨L,hL⟩ := left_inverse (A.restrictScalars ℝ) hinj hclosed
  have h₀ : (L ∘ b) 0 = 0 := by
    have hb : b 0 = 0 := hder.1
    simp [hb]
  have hs : ContDiffAt ℝ 1 (L ∘ b) 0 := L.contDiff.contDiffAt.comp 0 hder.2.1
  have hd : HasFDerivAt (L ∘ b) (ContinuousLinearMap.id ℝ (G × H)) 0 := by
    have he : L.comp (A.restrictScalars ℝ) = ContinuousLinearMap.id ℝ (G × H) :=
      ContinuousLinearMap.ext hL
    rw [← he]
    exact L.hasFDerivAt.comp 0 hder.2.2
  obtain ⟨c,_,_,_,he,_⟩ := TwoLevelSlice.inverse_at_zero h₀ hs hd
  refine ⟨{x | c (L (b x)) = x},he,?_⟩
  intro x hx y hy hxy
  exact (show c (L (b x)) = x from hx).symm.trans
    ((congrArg (fun z => c (L z)) hxy).trans hy)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
