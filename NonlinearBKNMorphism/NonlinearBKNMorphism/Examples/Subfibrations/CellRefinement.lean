import NonlinearBKNMorphism.Examples.Subfibrations.EulerCells

/-!
# Refinement of a finite surface decomposition

Each open cell can be partitioned independently. If its contribution
to the alternating count is preserved, the total count is unchanged.
-/

open Set Topology
namespace NonlinearBKNMorphism.Subexamples.MultiSection.SurfaceCells
variable {S ι κ : Type*} [TopologicalSpace S] (C : SurfaceCells S ι)

def Vertex (s : S) : Prop := ∃ i, C.dim i = 0 ∧ C.point i = s

theorem adapted_iff_vertex {R : Set S} : C.Adapted R ↔ ∀ s, s ∉ R → C.Vertex s := by
  refine ⟨fun _h _ hs => C.vertex_of_compl _h hs,?_⟩
  intro h i hi z
  by_contra hs
  obtain ⟨j,hj,hp⟩ := h _ hs
  have he : i = j := (C.partition (C.embed i z)).unique ⟨z,rfl⟩ ⟨0,hp⟩
  exact hi (he.symm ▸ hj)

/-- Change only the index type of the cells. -/
def reindex (e : κ ≃ ι) : SurfaceCells S κ where
  dim k := C.dim (e k)
  embed k := C.embed (e k)
  embedding k := C.embedding (e k)
  partition s := by
    obtain ⟨i,hi,hu⟩ := C.partition s
    exact ⟨e.symm i,by change s ∈ range (C.embed (e (e.symm i))); rwa [e.apply_symm_apply], fun j hj => (e.eq_symm_apply).mpr (hu (e j) hj)⟩

theorem vertex_reindex (e : κ ≃ ι) {s : S} (h : C.Vertex s) : (C.reindex e).Vertex s := by
  obtain ⟨i,hi,hp⟩ := h
  refine ⟨e.symm i,?_,?_⟩
  · change C.dim (e (e.symm i)) = 0
    rwa [e.apply_symm_apply]
  · change C.point (e (e.symm i)) = s
    rwa [e.apply_symm_apply]

theorem euler_reindex [Fintype ι] [Fintype κ] (e : κ ≃ ι) : (C.reindex e).euler = C.euler := by
  rw [euler,euler,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  exact Equiv.sum_comp e (fun i => sign (C.dim i))

variable {n : ι → ℕ} (F : (i : ι) → SurfaceCells (RealCell (C.dim i)) (Fin (n i)))

/-- Refine each cell by the prescribed partition of its domain. -/
def refineCells : SurfaceCells S ((i : ι) × Fin (n i)) where
  dim j := (F j.1).dim j.2
  embed j := C.embed j.1 ∘ (F j.1).embed j.2
  embedding j := (C.embedding j.1).comp ((F j.1).embedding j.2)
  partition s := by
    obtain ⟨i,⟨x,hx⟩,hu⟩ := C.partition s
    obtain ⟨a,⟨z,hz⟩,hv⟩ := (F i).partition x
    refine ⟨⟨i,a⟩,⟨z,(congrArg (C.embed i) hz).trans hx⟩,?_⟩
    rintro ⟨j,b⟩ ⟨y,hy⟩
    have h : j = i := hu j ⟨(F j).embed b y,hy⟩
    subst j
    exact congrArg (Sigma.mk i) (hv b ⟨y,(C.embedding i).injective (hy.trans hx.symm)⟩)

theorem lift_vertex (i : ι) {x : RealCell (C.dim i)} (h : (F i).Vertex x) :
    (C.refineCells F).Vertex (C.embed i x) := by
  obtain ⟨j,hj,hp⟩ := h
  exact ⟨⟨i,j⟩,hj,congrArg (C.embed i) hp⟩

theorem euler_refineCells [Fintype ι] (h : ∀ i, (F i).euler = sign (C.dim i)) :
    (C.refineCells F).euler = C.euler := by
  rw [euler,euler,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := h i
  rw [euler,finsum_eq_sum_of_fintype] at he
  exact he

end NonlinearBKNMorphism.Subexamples.MultiSection.SurfaceCells
