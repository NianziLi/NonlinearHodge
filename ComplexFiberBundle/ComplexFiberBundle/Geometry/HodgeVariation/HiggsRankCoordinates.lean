import ComplexFiberBundle.Geometry.HodgeVariation.HiggsKernelSlice
noncomputable section
open Set Filter Metric Module
open scoped Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
set_option maxHeartbeats 2400000
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {S : Set E} {f : E → F} {x : E}

/-- A coordinate change whose differential at x is identity flattens the
projection to the maximal-rank image. -/
theorem rank_coordinates (hf : ContDiffAt ℝ 1 f x)
    (hm : ∀ᶠ z in 𝓝 x, opRank (fderiv ℝ f z) ≤ opRank (fderiv ℝ f x)) :
    let L := fderiv ℝ f x
    ∃ (ψ u : E → E) (B : F →L[ℝ] E),
      (∀ y, L (B (L y)) = L y) ∧
      (∀ y, L (ψ y) = L (B (f y))) ∧ ContinuousAt ψ x ∧
      Tendsto u (𝓝 (ψ x)) (𝓝 x) ∧
      (∀ᶠ z in 𝓝 x, u (ψ z) = z) ∧
      (∀ᶠ y in 𝓝 (ψ x), ψ (u y) = y) ∧
      ∀ᶠ y in 𝓝 (ψ x), L y = L (ψ x) → f (u y) = f x := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let L := fderiv ℝ f x
  obtain ⟨B,hB⟩ := partial_inverse L
  let P := L.comp B
  let ψ := fun z => z + B (f z - L z)
  have hψ (z : E) : L (ψ z) = L (B (f z)) := by
    unfold ψ
    rw [map_add,map_sub,map_sub,hB]
    abel
  have hc : ContDiffAt ℝ 1 ψ x :=
    contDiffAt_id.add (B.contDiff.contDiffAt.comp x (hf.sub L.contDiff.contDiffAt))
  have hd : HasFDerivAt ψ ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) x := by
    have ha : HasFDerivAt f L x := (hf.differentiableAt one_ne_zero).hasFDerivAt
    have hb := B.hasFDerivAt.comp x (ha.sub L.hasFDerivAt)
    have hh : HasFDerivAt ψ (ContinuousLinearMap.id ℝ E + B.comp (L-L)) x :=
      (hasFDerivAt_id x).add hb
    rw [sub_self,ContinuousLinearMap.comp_zero,add_zero] at hh
    exact hh
  let u := hc.localInverse hd one_ne_zero
  have hu : u (ψ x) = x := hc.localInverse_apply_image hd one_ne_zero
  have hu' : ContDiffAt ℝ 1 u (ψ x) := hc.to_localInverse hd one_ne_zero
  have ht : Tendsto u (𝓝 (ψ x)) (𝓝 x) := by
    simpa only [hu] using hu'.continuousAt.tendsto
  have hr : ∀ᶠ y in 𝓝 (ψ x), ψ (u y) = y :=
    (hc.hasStrictFDerivAt hd one_ne_zero).eventually_right_inverse
  refine ⟨ψ,u,B,hB,hψ,hc.continuousAt,ht,
    (hc.hasStrictFDerivAt hd one_ne_zero).eventually_left_inverse,hr,?_⟩
  have he : (P ∘ (f ∘ u)) =ᶠ[𝓝 (ψ x)] L := by
    filter_upwards [hr] with y hy
    exact (hψ (u y)).symm.trans (congrArg L hy)
  have hs : ∀ᶠ y in 𝓝 (ψ x), DifferentiableAt ℝ (f ∘ u) y ∧
      opRank (fderiv ℝ (f ∘ u) y) ≤ opRank L := by
    filter_upwards [hu'.eventually (by simp),ht.eventually (hf.eventually (by simp)),
      ht.eventually hm] with y hy hy' hy''
    have h₁ := hy.differentiableAt one_ne_zero
    have h₂ := hy'.differentiableAt one_ne_zero
    refine ⟨h₂.comp y h₁,?_⟩
    rw [fderiv_comp y h₂ h₁]
    exact (rank_right _ _).trans hy''
  filter_upwards [rank_slice hs he] with y hy
  intro hy'
  exact (hy hy').trans (congrArg f hu)

theorem regular_of_maximal (hf : ContDiffAt ℝ 1 f x)
    (hm : ∀ᶠ z in 𝓝 x, opRank (fderiv ℝ f z) ≤ opRank (fderiv ℝ f x))
    (hi : ∀ᶠ z in 𝓝 x, f z = f x → z = x)
    (ho : ∀ V ∈ 𝓝 x, f '' V ∈ 𝓝 (f x)) :
    Function.Bijective (fderiv ℝ f x) := by
  obtain ⟨ψ,u,B,hB,hψ,hc,ht,hl,hr,hs⟩ := rank_coordinates hf hm
  let L := fderiv ℝ f x
  have hp : Function.Injective (L.comp B) := by
    apply isolated_linear (c := f x)
    have hv : ∀ᶠ y in 𝓝 x, u (ψ y) = y ∧
        (L (ψ y) = L (ψ x) → f (u (ψ y)) = f x) := hl.and (hc.eventually hs)
    filter_upwards [ho _ hv] with y hy
    obtain ⟨a,ha,rfl⟩ := hy
    intro he
    have ha' : L (ψ a) = L (ψ x) := (hψ a).trans (he.trans (hψ x).symm)
    exact (congrArg f ha.1.symm).trans (ha.2 ha')
  refine ⟨isolated_linear (c := ψ x) ?_,fun y => ⟨B y,hp (hB (B y))⟩⟩
  filter_upwards [hr,hs,ht.eventually hi] with y h₁ h₂ h₃
  intro he
  exact h₁.symm.trans (congrArg ψ (h₃ (h₂ he)))

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
end
