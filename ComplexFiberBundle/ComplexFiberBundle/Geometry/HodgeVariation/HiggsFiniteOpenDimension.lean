import ComplexFiberBundle.Geometry.HodgeVariation.HiggsRankCoordinates
noncomputable section
open Set Filter Metric Module
open scoped Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
set_option maxHeartbeats 2400000
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {S : Set E} {f : E → F} {x : E}

/-- Isolated fibers together with openness force equality of dimensions.
No assumption on the derivative of the map appears in the hypothesis. -/
theorem dimensions_of_finite_open (hS : IsOpen S) (hn : S.Nonempty)
    (hf : ∀ x ∈ S, ContDiffAt ℝ 1 f x)
    (hfin : ∀ y, {x ∈ S | f x = y}.Finite)
    (ho : ∀ V ⊆ S, IsOpen V → IsOpen (f '' V)) :
    finrank ℝ E = finrank ℝ F := by
  obtain ⟨x,hx,hm⟩ := maximal_derivative f hn
  have hm' : ∀ᶠ y in 𝓝 x, opRank (fderiv ℝ f y) ≤ opRank (fderiv ℝ f x) :=
    (hS.eventually_mem hx).mono hm
  have hi : ∀ᶠ y in 𝓝 x, f y = f x → y = x := by
    have hcl : IsClosed ({y ∈ S | f y = f x} \ {x}) :=
      ((hfin (f x)).sdiff).isClosed
    have hn' : x ∈ ({y ∈ S | f y = f x} \ {x})ᶜ := by simp
    filter_upwards [hS.mem_nhds hx,hcl.isOpen_compl.mem_nhds hn'] with y hy he
    intro e
    by_contra h
    exact he ⟨⟨hy,e⟩,h⟩
  have ho' (V : Set E) (hV : V ∈ 𝓝 x) : f '' V ∈ 𝓝 (f x) := by
    obtain ⟨W,hW,hw,hxW⟩ := _root_.mem_nhds_iff.mp (inter_mem hV (hS.mem_nhds hx))
    have h₁ := ho W (hW.trans inter_subset_right) hw
    exact mem_of_superset (h₁.mem_nhds ⟨x,hxW,rfl⟩) (image_mono (hW.trans inter_subset_left))
  have hb := regular_of_maximal (hf x hx) hm' hi ho'
  exact (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hb).finrank_eq

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam
end
