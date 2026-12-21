import NonlinearBKNMorphism.Examples.Subfibrations.SurfaceExists
import NonlinearBKNMorphism.Examples.Subfibrations.AdaptedEuler

/-!
# Example 5.28: the Euler count for a finite holomorphic map

For any nonconstant holomorphic map of compact connected Riemann
surfaces we construct decompositions of both surfaces. The difference
between the degree times the base count and the source count is a sum
over the actual branch values. In particular this difference is
independent of the adapted decomposition. The proof uses no general
Riemann–Hurwitz theorem.

The Euler count here is the alternating count of embedded Euclidean
cells. No comparison to a homological definition is used.
-/

open Set
open scoped Manifold
noncomputable section
namespace NonlinearBKNMorphism.Subexamples.MultiSection

variable {M S : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) 1 M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]
    [T2Space S] [ConnectedSpace S] {π : M → S}

def branchDeficit (π : M → S) : ℤ :=
  ∑ᶠ s : curveBranchValues π, ((curveDegree π : ℤ) - curveSheets π s.val)

/-- The deficit is intrinsic to the map. Each branch value appears once
with its full loss in the number of distinct preimages. -/
theorem SurfaceCells.Lifts.euler_difference {ι : Type*} [Fintype ι]
    {C : SurfaceCells S ι} {A : SurfaceCells M (C.Sheets π)}
    (h : C.Lifts π A) (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π)
    (hne : ∃ x y, π x ≠ π y) (had : C.Adapted (curveBranchValues π)ᶜ) :
    (curveDegree π : ℤ) * C.euler - A.euler = branchDeficit π := by
  classical
  let _ : Fintype (curveBranchValues π) := (finite_branch_values hπ hne).fintype
  rw [h.deficit hπ hne had,branchDeficit,finsum_eq_sum_of_fintype]
  let B := Finset.univ.filter (fun i => C.point i ∈ curveBranchValues π)
  calc
    _ = ∑ i ∈ B, ((curveDegree π : ℤ) - curveSheets π (C.point i)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i hi hn
      have hr : C.point i ∉ curveBranchValues π :=
        fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩)
      rw [((curve_degree_formula hπ hne).2.2.1 _).mpr hr,sub_self]
    _ = _ := by
      refine Finset.sum_bij
        (fun i (hi : i ∈ B) => (⟨C.point i,(Finset.mem_filter.mp hi).2⟩ : curveBranchValues π))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro i _ j _ he
        have hh : C.point i = C.point j := congrArg Subtype.val he
        exact (C.partition (C.point j)).unique ⟨0,hh⟩ ⟨0,rfl⟩
      · intro s _
        obtain ⟨i,_,hi⟩ := C.vertex_of_compl had (s := s.val) (fun h => h s.property)
        exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.symm ▸ s.property⟩,Subtype.ext hi⟩

theorem branchDeficit_nonneg (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π)
    (hne : ∃ x y, π x ≠ π y) : 0 ≤ branchDeficit π := by
  let _ : Fintype (curveBranchValues π) := (finite_branch_values hπ hne).fintype
  rw [branchDeficit,finsum_eq_sum_of_fintype]
  exact Finset.sum_nonneg fun s _ => sub_nonneg.mpr
    (Int.ofNat_le.mpr ((curve_degree_formula hπ hne).2.1 s.val))

/-- The count for any finite base decomposition. The refined base
decomposition has the original Euler count. -/
theorem curve_euler_any {ι : Type*} [Fintype ι]
    (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) (hne : ∃ x y, π x ≠ π y)
    (C : SurfaceCells S ι) :
    ∃ (n : ℕ) (D : SurfaceCells S (Fin n)), D.euler = C.euler ∧
    D.Adapted (curveBranchValues π)ᶜ ∧ Finite (D.Sheets π) ∧
    ∃ A : SurfaceCells M (D.Sheets π), D.Lifts π A ∧
      (curveDegree π : ℤ) * C.euler - A.euler = branchDeficit π ∧
      ((∀ x : M, mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π x ≠ 0) ↔
        A.euler = (curveDegree π : ℤ) * C.euler) := by
  obtain ⟨n,D,he,ha,hf,A,hA,_,hi⟩ := curve_euler_refinement hπ hne C
  exact ⟨n,D,he,ha,hf,A,hA,he ▸ hA.euler_difference hπ hne ha,hi⟩

variable [CompactSpace S]

/-- Existence and the equality test from the original curve hypotheses
alone. All cell counts are finite. No atlas, cells, branch values or
degree are supplied separately. -/
theorem curve_euler_528 (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π)
    (hne : ∃ x y, π x ≠ π y) :
    ∃ (n : ℕ) (C : SurfaceCells S (Fin n)),
      C.Adapted (curveBranchValues π)ᶜ ∧ Finite (C.Sheets π) ∧
      ∃ A : SurfaceCells M (C.Sheets π), C.Lifts π A ∧
        (curveDegree π : ℤ) * C.euler - A.euler = branchDeficit π ∧
        A.euler ≤ (curveDegree π : ℤ) * C.euler ∧
        ((∀ x : M, mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π x ≠ 0) ↔
          A.euler = (curveDegree π : ℤ) * C.euler) ∧
        (IsCoveringMap π ↔ A.euler = (curveDegree π : ℤ) * C.euler) := by
  obtain ⟨_,⟨B⟩⟩ := finite_surface_cells S
  obtain ⟨n,C,he,ha,hf,A,hA,hd,hi⟩ := curve_euler_any hπ hne B
  rw [← he] at hd hi
  exact ⟨n,C,ha,hf,A,hA,hd,sub_nonneg.mp (hd.symm ▸ branchDeficit_nonneg hπ hne),
    hi,(curve_unramified_iff_covering hπ).symm.trans hi⟩

end NonlinearBKNMorphism.Subexamples.MultiSection
