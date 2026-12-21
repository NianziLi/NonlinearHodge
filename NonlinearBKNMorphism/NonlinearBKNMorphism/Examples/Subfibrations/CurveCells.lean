import Mathlib.Analysis.Convex.Contractible
import NonlinearBKNMorphism.Examples.Subfibrations.CellLift
import NonlinearBKNMorphism.Examples.Subfibrations.DegreeFormula

/-!
# Lifting a decomposition into Euclidean cells

The input partitions the surface into embedded copies of a point, a
line and a plane. It can be obtained from the open simplices of a
triangulation. A branch value must be a vertex. The construction below
lifts the actual embeddings, including uniqueness of the cell through
every point of the covering surface.
-/

open Set Topology
namespace NonlinearBKNMorphism.Subexamples.MultiSection

abbrev RealCell (d : Fin 3) := Fin d.val → ℝ

/-- The disjoint open cells of a surface decomposition. Here “open”
refers to the individual Euclidean cells. An edge or vertex need not be
an open subset of the surface. -/
structure SurfaceCells (S : Type*) [TopologicalSpace S] (ι : Type*) where
  dim : ι → Fin 3
  embed : (i : ι) → RealCell (dim i) → S
  embedding : ∀ i, IsEmbedding (embed i)
  partition : ∀ s : S, ∃! i, s ∈ range (embed i)

namespace SurfaceCells

variable {M S ι : Type*} [TopologicalSpace M] [TopologicalSpace S] {π : M → S}
    {R : Set S}

private theorem lift_cell (hp : Continuous π) (hc : IsCoveringMapOn π R)
    (d : Fin 3) {f : RealCell d → S} (he : IsEmbedding f) (hr : d ≠ 0 → ∀ z, f z ∈ R) :
    ∃ q : (π ⁻¹' {f 0}) → RealCell d → M, (∀ i, IsEmbedding (q i)) ∧
      (∀ i z, π (q i z) = f z) ∧ (∀ i, q i 0 = i.val) ∧
      ∀ z : RealCell d, ∀ x : M, π x = f z → ∃! i, q i z = x := by
  by_cases hd : d = 0
  · subst d
    have hz (z : RealCell 0) : z = 0 := funext fun i => Fin.elim0 i
    refine ⟨fun i _ => i.val,?_,?_,fun _ => rfl,?_⟩
    · intro i
      apply IsEmbedding.of_comp continuous_const hp
      have h : π ∘ (fun _ : RealCell 0 => i.val) = f := funext fun z =>
        (show π i.val = f 0 from i.property).trans (congrArg f (hz z).symm)
      rwa [h]
    · intro i z
      rw [hz z]
      exact i.property
    · intro z x hx
      rw [hz z] at hx
      exact ⟨⟨x,hx⟩,rfl,fun _ hy => Subtype.ext hy⟩
  · exact lift_open_cell hp hc he (hr hd) 0

variable (C : SurfaceCells S ι)

def point (i : ι) : S := C.embed i 0

abbrev Sheets (π : M → S) := (i : ι) × ↥(π ⁻¹' {C.point i})

/-- Positive-dimensional cells are contained in the covering locus. -/
def Adapted (R : Set S) : Prop := ∀ i, C.dim i ≠ 0 → ∀ z, C.embed i z ∈ R

/-- Over every cell, each lift has the same dimension and projects
bijectively to the cell. Over a vertex the lifts are its preimages. -/
def Lifts (π : M → S) (A : SurfaceCells M (C.Sheets π)) : Prop :=
  (∀ i, A.dim i = C.dim i.1) ∧
    ∀ i, BijOn π (range (A.embed i)) (range (C.embed i.1))

theorem exists_lift (hp : Continuous π) (hc : IsCoveringMapOn π R) (hr : C.Adapted R) :
    ∃ A : SurfaceCells M (C.Sheets π), C.Lifts π A := by
  choose q he hq h₀ hu using fun i => lift_cell hp hc _ (C.embedding i) (hr i)
  let Q (j : C.Sheets π) := q j.1 j.2
  have hi (j : C.Sheets π) {x : M} (hx : x ∈ range (Q j)) :
      π x ∈ range (C.embed j.1) := by
    obtain ⟨z,rfl⟩ := hx
    exact ⟨z,(hq _ _ _).symm⟩
  have unique (x : M) : ∃! j, x ∈ range (Q j) := by
    obtain ⟨i,⟨z,hz⟩,hm⟩ := C.partition (π x)
    obtain ⟨a,ha,ha'⟩ := hu i z x hz.symm
    refine ⟨⟨i,a⟩,⟨z,ha⟩,?_⟩
    rintro ⟨k,b⟩ hb
    have hk : k = i := hm k (hi _ hb)
    subst k
    obtain ⟨w,hw⟩ := hb
    have hw' : w = z := (C.embedding i).injective
      ((hq i b w).symm.trans ((congrArg π hw).trans hz.symm))
    subst w
    exact congrArg (Sigma.mk i) (ha' b hw)
  refine ⟨⟨fun j => C.dim j.1,Q,fun j => he _ _,unique⟩,fun _ => rfl,?_⟩
  intro j
  refine ⟨fun _ hx => hi _ hx,?_,?_⟩
  · rintro _ ⟨z,rfl⟩ _ ⟨w,rfl⟩ h
    have heq := (C.embedding j.1).injective
      ((hq j.1 j.2 z).symm.trans (h.trans (hq j.1 j.2 w)))
    exact congrArg (Q j) heq
  · rintro _ ⟨z,rfl⟩
    exact ⟨Q j z,⟨z,rfl⟩,hq _ _ _⟩

theorem vertex_of_compl (hr : C.Adapted R) {s : S} (hs : s ∉ R) :
    ∃ i, C.dim i = 0 ∧ C.point i = s := by
  obtain ⟨i,⟨z,rfl⟩,_⟩ := C.partition s
  have hd : C.dim i = 0 := by_contra fun h => hs (hr i h z)
  have hz : z = 0 := by
    funext a
    exact (Nat.not_lt_zero _ (a.isLt.trans_eq (congrArg Fin.val hd))).elim
  exact ⟨i,hd,congrArg (C.embed i) hz.symm⟩

end SurfaceCells
end NonlinearBKNMorphism.Subexamples.MultiSection
