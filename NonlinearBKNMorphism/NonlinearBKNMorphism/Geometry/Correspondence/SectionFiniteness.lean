import NonlinearBKNMorphism.Geometry.Correspondence.SectionBounds

/-!
# Finite-dimensionality of the complete system

Finitely many sample points detect a section by the maximum of its
pointwise norm on the compact manifold.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open Filter Set
open scoped Manifold Topology

namespace NonlinearBKNMorphism.ProjectiveMonodromy.Coordinates

universe u
variable {Y : ComplexManifold.{u}} {I : Type} [Fintype I] (c : Coordinates Y I)
  [CompactSpace Y.carrier]

theorem sampling :
    ∃ t : Finset Y.carrier, ∀ s ∈ c.sections, (∀ y ∈ t, s y = 0) → s = 0 := by
  classical
  choose O ho hy hmax using c.sampling_neighborhood
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover O ho
    (fun y _ => mem_iUnion.mpr ⟨y,hy y⟩)
  refine ⟨t,?_⟩
  intro s hs hz
  ext z
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn ⟨z,mem_univ _⟩
    (c.valueNorm_continuous hs).continuousOn
  obtain ⟨y,hyt,hxy⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  have h := hmax y s hs (hz y hyt) x hxy hx
  have hle := hx (mem_univ z)
  simp only [valueNorm,h,norm_zero,zero_div] at hle
  exact norm_le_zero_iff.mp ((div_le_iff₀ (norm_pos_iff.mpr (c.nonzero z))).mp hle |>.trans
    (zero_mul _).le)

theorem finite_sections : FiniteDimensional ℂ c.sections := by
  obtain ⟨t,ht⟩ := c.sampling
  let A : c.sections →ₗ[ℂ] (↥t → ℂ) :=
    { toFun := fun s y => s.val y.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply FiniteDimensional.of_injective A
  apply (injective_iff_map_eq_zero A).mpr
  intro s hs
  exact Subtype.ext (ht s.val s.property fun y hy => congrFun hs ⟨y,hy⟩)

end NonlinearBKNMorphism.ProjectiveMonodromy.Coordinates
