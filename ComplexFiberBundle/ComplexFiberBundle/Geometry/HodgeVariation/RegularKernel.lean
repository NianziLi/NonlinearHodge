import ComplexFiberBundle.Geometry.HodgeVariation.SplitSurjection
import ComplexFiberBundle.Geometry.HodgeVariation.OrbitCoordinates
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

/-- Smooth solutions determine the whole kernel by closedness of the
gauge range and finite dimensionality of the slice. -/
theorem split_kernel (D : E →L[ℂ] N) (U : G →L[ℂ] E) (V : H →L[ℂ] E)
    (hs : Function.Surjective D) (hi : Function.Injective U)
    (hc : IsClosed (range U))
    (hu : ∀ g, D (U g) = 0) (hv : ∀ h, D (V h) = 0)
    (ht : ∀ h, V h ∈ range U → h = 0)
    (S : Set E) (hd : ∀ z, D z = 0 → z ∈ closure S)
    (hk : ∀ z ∈ S, ∃ g h, U g + V h = z) :
    ∃ e : ((G × H) × N) ≃L[ℂ] E,
      (∀ v, e (v,0) = U v.1 + V v.2) ∧ ∀ v w, D (e (v,w)) = w := by
  let _ := FiniteDimensional.completeSpace ℂ H
  apply splitSurjective D (U.coprod V) hs
  · rintro ⟨g,h⟩ ⟨g',h'⟩ he
    change U g + V h = U g' + V h' at he
    have ht' : h - h' = 0 := by
      apply ht
      refine ⟨g' - g,?_⟩
      rw [map_sub,map_sub]
      rw [sub_eq_sub_iff_add_eq_add]
      exact he.symm.trans (add_comm _ _)
    obtain rfl : h = h' := sub_eq_zero.mp ht'
    rw [hi (add_right_cancel he)]
  · have hd' : closure S ⊆ range (U.coprod V) := by
      apply closure_minimal _ (isClosed_range_coprod U V hc)
      intro z hz
      obtain ⟨g,h,he⟩ := hk z hz
      exact ⟨(g,h),he⟩
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      change D (U v.1 + V v.2) = 0
      rw [map_add,hu,hv,add_zero]
    · exact fun hz => hd' (hd z hz)

omit [CompleteSpace E] in
/-- A parametrized family with the correct linearization covers
every nearby solution, including the low regularity solutions. -/
theorem regular_coverage {A : G →L[ℂ] E} {D : E →L[ℂ] N}
    (e : (G × N) ≃L[ℂ] E) (he : ∀ v, e (v,0) = A v)
    (hD : ∀ v w, D (e (v,w)) = w) {F : E → N}
    (hf : F 0 = 0) (sf : ContDiffAt ℂ 1 F 0) (df : HasFDerivAt F D 0)
    {a : G → E} (ha : a 0 = 0) (sa : ContDiffAt ℝ 1 a 0)
    (da : HasFDerivAt a (A.restrictScalars ℝ) 0)
    (hz : ∀ᶠ x in 𝓝 0, F (a x) = 0) :
    ∀ U ∈ 𝓝 0, ∀ᶠ y in 𝓝 0, F y = 0 → y ∈ a '' U := by
  have eqn : Equation (F ∘ e) := by
    have df' : HasFDerivAt F D (e 0) := by simpa only [map_zero] using df
    have sf' : ContDiffAt ℂ 1 F (e 0) := by simpa only [map_zero] using sf
    have hp : D.comp e.toContinuousLinearMap = ContinuousLinearMap.snd ℂ G N :=
      ContinuousLinearMap.ext fun v => hD v.1 v.2
    refine ⟨by simp [hf],sf'.comp 0 e.toContinuousLinearMap.contDiff.contDiffAt,?_⟩
    rw [← hp]
    exact df'.comp 0 e.toContinuousLinearMap.hasFDerivAt
  obtain ⟨ψ,_,_,_,_,hu⟩ := graph eqn
  let r := e.symm ∘ a
  let L := e.symm.toContinuousLinearMap.restrictScalars ℝ
  have hr : r 0 = 0 := by simp [r,ha]
  have sr : ContDiffAt ℝ 1 r 0 := L.contDiff.contDiffAt.comp 0 sa
  have dr : HasFDerivAt r (ContinuousLinearMap.inl ℝ G N) 0 := by
    have hp : L.comp (A.restrictScalars ℝ) = ContinuousLinearMap.inl ℝ G N := by
      apply ContinuousLinearMap.ext
      intro v
      change e.symm (A v) = (v,0)
      rw [← he,e.symm_apply_apply]
    rw [← hp]
    exact L.hasFDerivAt.comp 0 da
  have hz' : ∀ᶠ x in 𝓝 0, (F ∘ e) (r x) = 0 := by simpa [r] using hz
  obtain ⟨c,hc,sc,_,_,hinv⟩ := inverse_on_graph hu hr sr dr hz'
  intro U hU
  have tc : Tendsto c (𝓝 0) (𝓝 0) := by simpa only [ContinuousAt,hc] using sc.continuousAt
  have te : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,map_zero] using (e.symm.continuous.continuousAt (x := 0))
  filter_upwards [te.eventually hinv,(tc.comp te).eventually hU] with y hy hy'
  intro hfy
  refine ⟨c (e.symm y),hy',?_⟩
  exact e.symm.injective (hy (by simpa using hfy)).symm

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
