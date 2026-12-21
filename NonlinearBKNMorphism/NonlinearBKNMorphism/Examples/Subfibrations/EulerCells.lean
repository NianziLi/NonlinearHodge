import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import NonlinearBKNMorphism.Examples.Subfibrations.CurveCells

/-!
# An Euler count for ramified maps of compact Riemann surfaces

The count is the alternating number of Euclidean cells in a specified
finite decomposition. A decomposition of the base adapted to the finite
branch set suffices. Its lift is constructed by covering space theory.
Every edge and face has exactly the generic number of lifts. A vertex
can have fewer lifts, and a strict deficit occurs precisely at a branch
value. No Riemann–Hurwitz formula is assumed.
-/

open Set
open scoped Manifold
namespace NonlinearBKNMorphism.Subexamples.MultiSection
namespace SurfaceCells

variable {M S ι : Type*} [TopologicalSpace M] [TopologicalSpace S] {π : M → S}

def sign (d : Fin 3) : ℤ := if d = 1 then -1 else 1

/-- Number of vertices minus number of edges plus number of faces of
the given decomposition. All applications below have finite index. -/
noncomputable def euler (C : SurfaceCells S ι) : ℤ := ∑ᶠ i, sign (C.dim i)

variable [Fintype ι] {C : SurfaceCells S ι} {A : SurfaceCells M (C.Sheets π)}

theorem Lifts.euler_eq (h : C.Lifts π A) (hf : ∀ s : S, (π ⁻¹' {s}).Finite) :
    A.euler = ∑ i, (curveSheets π (C.point i) : ℤ) * sign (C.dim i) := by
  let _ : ∀ i : ι, Fintype (π ⁻¹' {C.point i}) := fun i => (hf (C.point i)).fintype
  rw [euler, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  simp only [h.1, Finset.sum_const,Finset.card_univ, nsmul_eq_mul, curveSheets,
    Nat.card_eq_fintype_card]

variable [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) 1 M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]
    [T2Space S] [ConnectedSpace S]

theorem Lifts.deficit (h : C.Lifts π A)
    (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) (hne : ∃ x y, π x ≠ π y)
    (had : C.Adapted (curveBranchValues π)ᶜ) :
    (curveDegree π : ℤ) * C.euler - A.euler =
      ∑ i, ((curveDegree π : ℤ) - curveSheets π (C.point i)) := by
  have hf := (finite_curve_map hπ hne).2.2
  rw [h.euler_eq hf, euler, finsum_eq_sum_of_fintype, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : C.dim i = 0
  · simp [hx,sign]
  · have he : curveSheets π (C.point i) = curveDegree π :=
      ((curve_degree_formula hπ hne).2.2.1 _).mpr (had i hx 0)
    rw [he,sub_self,sub_self]

/-- The equality case of the Euler count follows from the pointwise
nonnegativity of the loss in the number of lifts of each vertex. -/
theorem Lifts.euler_criterion (h : C.Lifts π A)
    (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) (hne : ∃ x y, π x ≠ π y)
    (had : C.Adapted (curveBranchValues π)ᶜ) :
    (∀ x : M, mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π x ≠ 0) ↔
      A.euler = (curveDegree π : ℤ) * C.euler := by
  have hle (i : ι) : 0 ≤ (curveDegree π : ℤ) - curveSheets π (C.point i) :=
    sub_nonneg.mpr (Int.ofNat_le.mpr ((curve_degree_formula hπ hne).2.1 _))
  rw [eq_comm (a := A.euler), ← sub_eq_zero,h.deficit hπ hne had,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hle i)]
  constructor
  · intro hreg i _
    rw [(curve_unramified_iff_degree hπ hne).mp hreg (C.point i),sub_self]
  · intro hd
    rw [curve_unramified_iff_covering hπ,← curveBranchValues_eq_empty_iff hπ,
      eq_empty_iff_forall_notMem]
    intro s hs
    obtain ⟨i,_,hi⟩ := C.vertex_of_compl had (show s ∉ (curveBranchValues π)ᶜ from fun h => h hs)
    have he : curveSheets π (C.point i) = curveDegree π :=
      Int.ofNat_inj.mp (sub_eq_zero.mp (hd i (Finset.mem_univ i))).symm
    rw [hi] at he
    exact ((curve_degree_formula hπ hne).2.2.1 s).mp he hs

end SurfaceCells

variable {M S ι : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) 1 M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]
    [T2Space S] [ConnectedSpace S] {π : M → S}

/-- The source decomposition and its Euler count are both obtained
from the given finite decomposition of the base, with all branch values
among the vertices. -/
theorem curve_euler_cells [Fintype ι] (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π)
    (hne : ∃ x y, π x ≠ π y) (C : SurfaceCells S ι) (had : C.Adapted (curveBranchValues π)ᶜ) :
    Finite (C.Sheets π) ∧ ∃ A : SurfaceCells M (C.Sheets π), C.Lifts π A ∧
      (curveDegree π : ℤ) * C.euler - A.euler =
        ∑ i, ((curveDegree π : ℤ) - curveSheets π (C.point i)) ∧
      ((∀ x : M, mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π x ≠ 0) ↔
        A.euler = (curveDegree π : ℤ) * C.euler) := by
  have hf := (finite_curve_map hπ hne).2.2
  let _ : ∀ i : ι, Finite (π ⁻¹' {C.point i}) := fun i => (hf (C.point i)).to_subtype
  obtain ⟨A,hA⟩ := C.exists_lift hπ.continuous (covering_regular_values hπ) had
  exact ⟨inferInstance,A,hA,hA.deficit hπ hne had,hA.euler_criterion hπ hne had⟩

end NonlinearBKNMorphism.Subexamples.MultiSection
