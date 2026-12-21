import NonlinearBKNMorphism.Geometry.HodgeVariation.CanonicalCorrection

noncomputable section
open Filter Topology Set Metric Complex
open scoped ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] in
theorem dd_le_delta (h : ComplexAtlas X) :
    LinearMap.range (dd h) ≤ LinearMap.range (delta h 1) := by
  rintro _ ⟨u,rfl⟩
  exact ⟨gradient h u,rfl⟩

theorem dd_decompose (h : ComplexAtlas X) (α β : ↥(forms X 1 1))
    (hb : β ∉ LinearMap.range (delta h 1)) :
    ∃ c : ℂ, α - c • β ∈ LinearMap.range (dd h) := by
  obtain ⟨⟨a,b⟩,hc,he⟩ := dependent_mod_dd h α β
  change a • α + b • β ∈ LinearMap.range (dd h) at he
  have ha : a ≠ 0 := by
    rintro rfl
    have hb' : b ≠ 0 := fun he => hc (Prod.ext rfl he)
    rw [zero_smul,zero_add] at he
    have hq := (LinearMap.range (dd h)).smul_mem b⁻¹ he
    rw [inv_smul_smul₀ hb'] at hq
    exact hb (dd_le_delta h hq)
  refine ⟨-(a⁻¹ * b),?_⟩
  have hq := (LinearMap.range (dd h)).smul_mem a⁻¹ he
  rw [smul_add,inv_smul_smul₀ ha,smul_smul] at hq
  have hn : (-(a⁻¹ * b)) • β = -((a⁻¹ * b) • β) := by
    apply Subtype.ext
    funext x
    exact neg_mul (a⁻¹ * b) (β.val x)
  rw [hn,sub_neg_eq_add]
  exact hq

/-- Every ∂̄-derivative of a smooth canonical form has a scalar potential. -/
theorem canonical_exact (h : ComplexAtlas X) (a : ↥(forms X 1 0)) :
    ∃ f : ↥(forms X 0 0), delta h 1 (gradient h f) = delta h 1 a := by
  obtain ⟨β,hb⟩ := nonexact h
  obtain ⟨c,hc⟩ := dd_decompose h (delta h 1 a) β hb
  have h0 : c = 0 := by
    by_contra hn
    have hq := (LinearMap.range (delta h 1)).sub_mem (LinearMap.mem_range_self _ a)
      (dd_le_delta h hc)
    rw [sub_sub_cancel] at hq
    have he := (LinearMap.range (delta h 1)).smul_mem c⁻¹ hq
    rw [inv_smul_smul₀ hn] at he
    exact hb he
  rw [h0,zero_smul,sub_zero] at hc
  exact hc

theorem dd_range (h : ComplexAtlas X) :
    LinearMap.range (dd h) = LinearMap.range (delta h 1) := by
  refine le_antisymm (dd_le_delta h) ?_
  rintro _ ⟨a,rfl⟩
  exact canonical_exact h a

theorem canonical_equiv (h : ComplexAtlas X) :
    Nonempty (ℂ ≃ₗ[ℂ] (↥(forms X 1 1) ⧸ LinearMap.range (delta h 1))) := by
  obtain ⟨β,hb⟩ := nonexact h
  let R := LinearMap.range (delta h 1)
  let L := LinearMap.toSpanSingleton ℂ _ (R.mkQ β)
  have hβ : R.mkQ β ≠ 0 := fun he => hb ((Submodule.Quotient.mk_eq_zero R).mp he)
  have hi : Function.Injective L := by
    intro a b hab
    exact smul_left_injective ℂ hβ hab
  have hs : Function.Surjective L := by
    intro v
    obtain ⟨α,rfl⟩ := R.mkQ_surjective v
    obtain ⟨c,hc⟩ := dd_decompose h α β hb
    refine ⟨c,?_⟩
    change c • R.mkQ β = R.mkQ α
    rw [← map_smul,eq_comm]
    exact (Submodule.Quotient.eq R).mpr (dd_le_delta h hc)
  exact ⟨LinearEquiv.ofBijective L ⟨hi,hs⟩⟩

theorem canonical_dimension (h : ComplexAtlas X) :
    FiniteDimensional ℂ (↥(forms X 1 1) ⧸ LinearMap.range (delta h 1)) ∧
    Module.finrank ℂ (↥(forms X 1 1) ⧸ LinearMap.range (delta h 1)) = 1 := by
  obtain ⟨e⟩ := canonical_equiv h
  exact ⟨FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective,
    e.symm.finrank_eq.trans (Module.finrank_self ℂ)⟩

theorem dd_dimension (h : ComplexAtlas X) :
    FiniteDimensional ℂ (↥(forms X 1 1) ⧸ LinearMap.range (dd h)) ∧
    Module.finrank ℂ (↥(forms X 1 1) ⧸ LinearMap.range (dd h)) = 1 := by
  rw [dd_range h]
  exact canonical_dimension h

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
end
