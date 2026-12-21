import NonlinearBKNMorphism.Examples.Subfibrations.CurveCells

/-!
# Finite partitions of subsets of a surface

Cells are embedded in the subspace topology. Finite disjoint unions
concatenate their partitions, without any condition on the closures of
the pieces. This allows edges and vertices on the boundary of a face.
-/

open Set Topology
namespace NonlinearBKNMorphism.Subexamples.MultiSection

def Cellular {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ n : ℕ, Nonempty (SurfaceCells s (Fin n))

namespace Cellular

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s t : Set X} {u : Set Y}

theorem of_finite_cells {ι : Type*} [Finite ι] (C : SurfaceCells s ι) : Cellular s := by
  let _ := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι,⟨⟨fun i => C.dim (e.symm i),fun i => C.embed (e.symm i),
    fun i => C.embedding (e.symm i),?_⟩⟩⟩
  intro x
  obtain ⟨i,hi,hu⟩ := C.partition x
  refine ⟨e i,?_,?_⟩
  · change x ∈ range (C.embed (e.symm (e i)))
    rwa [e.symm_apply_apply]
  · intro j hj
    exact e.symm.injective ((hu _ hj).trans (e.symm_apply_apply i).symm)

private def move {ι : Type*} (C : SurfaceCells X ι) (e : X ≃ₜ Y) : SurfaceCells Y ι where
  dim := C.dim
  embed i := e ∘ C.embed i
  embedding i := e.isEmbedding.comp (C.embedding i)
  partition y := by
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨i,⟨v,rfl⟩,hu⟩ := C.partition x
    refine ⟨i,⟨v,rfl⟩,?_⟩
    rintro j ⟨w,h⟩
    exact hu j ⟨w,e.injective h⟩

theorem homeomorph (hs : Cellular s) (e : ↥s ≃ₜ ↥u) : Cellular u := by
  obtain ⟨n,⟨C⟩⟩ := hs
  exact ⟨n,⟨move C e⟩⟩

theorem congr (hs : Cellular s) (h : s = t) : Cellular t := h ▸ hs

theorem empty : Cellular (∅ : Set X) := by
  refine ⟨0,⟨⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩⟩⟩
  intro x
  exact False.elim x.property

theorem of_cell (d : Fin 3) (e : RealCell d ≃ₜ ↥s) : Cellular s := by
  refine ⟨1,⟨⟨fun _ => d,fun _ => e,fun _ => e.isEmbedding,?_⟩⟩⟩
  intro x
  exact ⟨0,e.surjective x,fun _ _ => Subsingleton.elim _ _⟩

theorem singleton (x : X) : Cellular {x} := by
  apply of_cell 0
  exact {
    toFun := fun _ => ⟨x,rfl⟩
    invFun := fun _ => 0
    left_inv := fun _ => funext fun i => Fin.elim0 i
    right_inv := fun _ => Subsingleton.elim _ _
    continuous_toFun := continuous_const
    continuous_invFun := continuous_const }

theorem of_line (e : ℝ ≃ₜ ↥s) : Cellular s :=
  of_cell 1 ((Homeomorph.funUnique (Fin 1) ℝ).trans e)

theorem of_plane (e : (ℝ × ℝ) ≃ₜ ↥s) : Cellular s :=
  of_cell 2 ((Homeomorph.piFinTwo (fun _ => ℝ)).trans e)

theorem image {f : X → Y} (hs : Cellular s) (he : IsEmbedding (s.domRestrict f)) :
    Cellular (f '' s) := by
  have eq : range (s.domRestrict f) = f '' s := by
    ext y
    constructor
    · rintro ⟨⟨x,hx⟩,rfl⟩
      exact ⟨x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  exact (hs.homeomorph he.toHomeomorph).congr eq

theorem iUnion {ι : Type*} [Finite ι] {A : ι → Set X}
    (h : ∀ i, Cellular (A i)) (hd : Pairwise (fun i j => Disjoint (A i) (A j))) :
    Cellular (⋃ i, A i) := by
  classical
  unfold Cellular at h
  choose n hC using h
  let C (i : ι) := Classical.choice (hC i)
  let f (i : ι) : A i → (⋃ j, A j) := fun x => ⟨x.val,mem_iUnion.mpr ⟨i,x.property⟩⟩
  have hf (i : ι) : IsEmbedding (f i) := by
    apply IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
    exact IsEmbedding.subtypeVal
  let d (a : (i : ι) × Fin (n i)) := (C a.1).dim a.2
  let g (a : (i : ι) × Fin (n i)) : RealCell (d a) → (⋃ i, A i) :=
    f a.1 ∘ (C a.1).embed a.2
  apply of_finite_cells (ι := (i : ι) × Fin (n i))
  refine ⟨d,g,fun a => (hf a.1).comp ((C a.1).embedding _),?_⟩
  intro x
  obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
  let y : A i := ⟨x.val,hi⟩
  obtain ⟨k,⟨v,hv⟩,hu⟩ := (C i).partition y
  refine ⟨⟨i,k⟩,⟨v,congrArg (f i) hv⟩,?_⟩
  rintro ⟨j,l⟩ ⟨w,hw⟩
  have hji : j = i := by
    by_contra hn
    have hx : x.val ∈ A j := by
      rw [← hw]
      exact ((C j).embed l w).property
    exact Set.disjoint_left.mp (hd hn) hx hi
  subst j
  have e : l = k := hu l ⟨w,(hf i).injective hw⟩
  subst l
  rfl

theorem union (hs : Cellular s) (ht : Cellular t) (hd : Disjoint s t) : Cellular (s ∪ t) := by
  let A : Bool → Set X := fun b => if b then t else s
  have h : ∀ i, Cellular (A i) := by
    rintro (_|_)
    · exact hs
    · exact ht
  have hp : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hn
    cases i <;> cases j
    · exact False.elim (hn rfl)
    · exact hd
    · exact hd.symm
    · exact False.elim (hn rfl)
  apply (iUnion h hp).congr
  ext x
  rw [mem_iUnion,mem_union]
  constructor
  · rintro ⟨b,hb⟩
    cases b
    · exact Or.inl hb
    · exact Or.inr hb
  · rintro (hx | hx)
    · exact ⟨false,hx⟩
    · exact ⟨true,hx⟩

theorem univ (h : Cellular (Set.univ : Set X)) :
    ∃ n : ℕ, Nonempty (SurfaceCells X (Fin n)) := by
  obtain ⟨n,⟨C⟩⟩ := h
  exact ⟨n,⟨move C (Homeomorph.Set.univ X)⟩⟩

end Cellular
end NonlinearBKNMorphism.Subexamples.MultiSection
