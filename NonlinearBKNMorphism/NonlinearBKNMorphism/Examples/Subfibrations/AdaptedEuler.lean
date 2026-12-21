import NonlinearBKNMorphism.Examples.Subfibrations.CellRefinement
import NonlinearBKNMorphism.Examples.Subfibrations.EuclideanRefinement

/-!
# Refinement at the branch values

A finite decomposition of the base can be made adapted without changing
its Euler count. No triangulation of the total space is supplied. Every
cell upstairs comes from lifting the refined decomposition.
-/

open Set Topology
open scoped Manifold
namespace NonlinearBKNMorphism.Subexamples.MultiSection

namespace SurfaceCells

variable {S ι : Type*} [TopologicalSpace S] [Fintype ι] (C : SurfaceCells S ι)

theorem split_at (s : S) : ∃ (n : ℕ) (D : SurfaceCells S (Fin n)),
    D.euler = C.euler ∧ D.Vertex s ∧ ∀ t, C.Vertex t → D.Vertex t := by
  classical
  obtain ⟨i,⟨x,rfl⟩,_⟩ := C.partition s
  let z (j : ι) : RealCell (C.dim j) := if h : i = j then h ▸ x else 0
  choose n F he hv using fun j => split_real_cell (C.dim j) (z j)
  let e := (Fintype.equivFin ((j : ι) × Fin (n j))).symm
  refine ⟨_,(C.refineCells F).reindex e,
    ((C.refineCells F).euler_reindex e).trans (C.euler_refineCells F he),?_,?_⟩
  · apply vertex_reindex
    have hi : z i = x := by simp [z]
    rw [← hi]
    exact C.lift_vertex F i (hv i)
  · rintro _ ⟨j,hj,rfl⟩
    have hz : z j = 0 := by
      funext a
      exact (Nat.not_lt_zero _ (a.isLt.trans_eq (congrArg Fin.val hj))).elim
    apply vertex_reindex
    change (C.refineCells F).Vertex (C.embed j 0)
    rw [← hz]
    exact C.lift_vertex F j (hv j)

theorem refine_finite {F : Set S} (hf : F.Finite) :
    ∃ (n : ℕ) (D : SurfaceCells S (Fin n)), D.euler = C.euler ∧ D.Adapted Fᶜ := by
  classical
  induction F, hf using Set.Finite.induction_on with
  | empty =>
    let e := (Fintype.equivFin ι).symm
    exact ⟨_,C.reindex e,C.euler_reindex e,fun _ _ _ => notMem_empty _⟩
  | @insert s F _ _ ih =>
    obtain ⟨_,D,he,ha⟩ := ih
    obtain ⟨n,A,he',hs,hh⟩ := D.split_at s
    refine ⟨n,A,he'.trans he,(A.adapted_iff_vertex).mpr ?_⟩
    intro t ht
    rcases (not_not.mp ht : t ∈ insert s F) with h | h
    · exact h.symm ▸ hs
    · exact hh t ((D.adapted_iff_vertex).mp ha t fun ht => ht h)

end SurfaceCells

variable {M S ι : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) 1 M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]
    [T2Space S] [ConnectedSpace S] {π : M → S}

theorem curve_euler_refinement [Fintype ι] (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π)
    (hne : ∃ x y, π x ≠ π y) (C : SurfaceCells S ι) :
    ∃ (n : ℕ) (D : SurfaceCells S (Fin n)), D.euler = C.euler ∧
    D.Adapted (curveBranchValues π)ᶜ ∧ Finite (D.Sheets π) ∧
    ∃ A : SurfaceCells M (D.Sheets π), D.Lifts π A ∧
      (curveDegree π : ℤ) * C.euler - A.euler =
        ∑ i, ((curveDegree π : ℤ) - curveSheets π (D.point i)) ∧
      ((∀ x : M, mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π x ≠ 0) ↔
        A.euler = (curveDegree π : ℤ) * C.euler) := by
  obtain ⟨n,D,he,ha⟩ := C.refine_finite (finite_branch_values hπ hne)
  refine ⟨n,D,he,ha,?_⟩
  rw [← he]
  exact curve_euler_cells hπ hne D ha

end NonlinearBKNMorphism.Subexamples.MultiSection
