import NonlinearBKNMorphism.Examples.Subfibrations.CellularSet

/-!
# Assembling a finite decomposition on a compact set

From a finite subcover, remove earlier members from each set before
taking the union. This construction will be used on the surface and on
a compact subset of a coordinate plane.
-/

open Set Topology
namespace NonlinearBKNMorphism.Subexamples.MultiSection
variable {X ι : Type*} [TopologicalSpace X]

theorem cellular_compact_cover {K A : Set X} (hk : IsCompact K) (ha : A ⊆ K)
    (B : ι → Set X) (ho : ∀ i, IsOpen (B i)) (hc : K ⊆ ⋃ i, B i)
    (h : ∀ (i : ι) (J : Finset ι),
      Cellular {x | x ∈ A ∧ x ∈ B i ∧ ∀ j ∈ J, x ∉ B j}) : Cellular A := by
  classical
  have hu (J : Finset ι) : Cellular (A ∩ ⋃ j ∈ J, B j) := by
    induction J using Finset.induction_on with
    | empty => simpa using (Cellular.empty (X := X))
    | @insert i J _ ih =>
      have hd : Disjoint {x | x ∈ A ∧ x ∈ B i ∧ ∀ j ∈ J, x ∉ B j}
          (A ∩ ⋃ j ∈ J, B j) := by
        refine Set.disjoint_left.mpr fun x hx hy => ?_
        obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hy.2
        exact hx.2.2 j hj hxj
      refine ((h i J).union ih hd).congr ?_
      ext x
      simp only [mem_union,mem_ofPred_eq,mem_inter_iff,mem_iUnion,Finset.mem_insert]
      constructor
      · rintro (⟨hx,hi,_⟩ | ⟨hx,j,hj,hz⟩)
        · exact ⟨hx,i,Or.inl rfl,hi⟩
        · exact ⟨hx,j,Or.inr hj,hz⟩
      · rintro ⟨hx,j,hj,hz⟩
        rcases hj with rfl | hj
        · by_cases he : ∃ j ∈ J, x ∈ B j
          · obtain ⟨k,hk,hz'⟩ := he
            exact Or.inr ⟨hx,k,hk,hz'⟩
          · exact Or.inl ⟨hx,hz,fun j hj hz => he ⟨j,hj,hz⟩⟩
        · exact Or.inr ⟨hx,j,hj,hz⟩
  obtain ⟨J,hJ⟩ := hk.elim_finite_subcover B ho hc
  exact (hu J).congr (inter_eq_self_of_subset_left (ha.trans hJ))

end NonlinearBKNMorphism.Subexamples.MultiSection
