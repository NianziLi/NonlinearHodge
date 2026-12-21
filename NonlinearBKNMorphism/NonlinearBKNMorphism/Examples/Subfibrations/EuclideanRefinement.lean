import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import NonlinearBKNMorphism.Examples.Subfibrations.EulerCells

/-! Refining one Euclidean cell at a prescribed point, without changing its Euler count. -/

open Set Topology
namespace NonlinearBKNMorphism.Subexamples.MultiSection

private def HasCellSplit (d : Fin 3) (x : RealCell d) : Prop :=
  ∃ (n : ℕ) (C : SurfaceCells (RealCell d) (Fin n)),
    C.euler = SurfaceCells.sign d ∧ ∃ i, C.dim i = 0 ∧ C.point i = x

private theorem split_vertex (x : RealCell 0) : HasCellSplit 0 x := by
  let C : SurfaceCells (RealCell 0) (Fin 1) :=
    { dim := fun _ => 0
      embed := fun _ => id
      embedding := fun _ => IsEmbedding.id
      partition := fun y => ⟨0, ⟨y, rfl⟩, fun _ _ => Subsingleton.elim _ _⟩ }
  refine ⟨1, C, ?_, 0, rfl, ?_⟩
  · simp [SurfaceCells.euler, finsum_eq_sum_of_fintype, C]
  · funext i
    exact Fin.elim0 i

/-- In one higher dimension, split along a coordinate hyperplane through
the point. Retain the refinement of that hyperplane and add two open half-spaces. -/
private theorem split_layer {d k : Fin 3} (e : RealCell d ≃ₜ ℝ × RealCell k)
    (hs : SurfaceCells.sign k = -SurfaceCells.sign d)
    (ih : ∀ y : RealCell k, HasCellSplit k y) (x : RealCell d) : HasCellSplit d x := by
  let a := (e x).1
  obtain ⟨n, C, hC, v, hv, hx⟩ := ih (e x).2
  let I := Option (Option (Fin n))
  let dim : I → Fin 3
    | none => d
    | some none => d
    | some (some i) => C.dim i
  let W : (i : I) → RealCell (dim i) → ℝ × RealCell k
    | none => Prod.map (fun t => a - Real.exp t) id ∘ e
    | some none => Prod.map (fun t => a + Real.exp t) id ∘ e
    | some (some i) => Prod.mk a ∘ C.embed i
  have hw (i : I) : IsEmbedding (W i) := by
    rcases i with _ | (_ | i)
    · exact (((Homeomorph.subLeft a).isEmbedding.comp Real.isOpenEmbedding_exp.isEmbedding).prodMap
        IsEmbedding.id).comp e.isEmbedding
    · exact (((Homeomorph.addLeft a).isEmbedding.comp Real.isOpenEmbedding_exp.isEmbedding).prodMap
        IsEmbedding.id).comp e.isEmbedding
    · exact (isEmbedding_prodMkRight a).comp (C.embedding i)
  have unique (p : ℝ × RealCell k) : ∃! i, p ∈ range (W i) := by
    obtain ⟨b, y⟩ := p
    have hl : (b, y) ∈ range (W none) ↔ b < a := by
      constructor
      · rintro ⟨z, hz⟩
        have h : a - Real.exp (e z).1 = b := congrArg Prod.fst hz
        rw [← h]
        exact sub_lt_self _ (Real.exp_pos _)
      · intro hb
        obtain ⟨t, ht⟩ := (show a - b ∈ range Real.exp by
          rw [Real.range_exp]; exact sub_pos.mpr hb)
        refine ⟨e.symm (t, y), ?_⟩
        change (a - Real.exp (e (e.symm (t, y))).1, (e (e.symm (t, y))).2) = (b, y)
        simp [ht]
    have hr : (b, y) ∈ range (W (some none)) ↔ a < b := by
      constructor
      · rintro ⟨z, hz⟩
        have h : a + Real.exp (e z).1 = b := congrArg Prod.fst hz
        rw [← h]
        exact lt_add_of_pos_right _ (Real.exp_pos _)
      · intro hb
        obtain ⟨t, ht⟩ := (show b - a ∈ range Real.exp by
          rw [Real.range_exp]; exact sub_pos.mpr hb)
        refine ⟨e.symm (t, y), ?_⟩
        change (a + Real.exp (e (e.symm (t, y))).1, (e (e.symm (t, y))).2) = (b, y)
        simp [ht]
    have hm (i : Fin n) : (b, y) ∈ range (W (some (some i))) ↔
        b = a ∧ y ∈ range (C.embed i) := by
      constructor
      · rintro ⟨z, hz⟩
        exact ⟨(congrArg Prod.fst hz).symm, z, congrArg Prod.snd hz⟩
      · rintro ⟨rfl, z, rfl⟩
        exact ⟨z, rfl⟩
    rcases lt_trichotomy b a with hb | hb | hb
    · refine ⟨none, hl.mpr hb, ?_⟩
      rintro (_ | (_ | i)) hi
      · rfl
      · exact (hb.not_gt (hr.mp hi)).elim
      · exact (hb.ne ((hm i).mp hi).1).elim
    · obtain ⟨i, hi, ui⟩ := C.partition y
      refine ⟨some (some i), (hm i).mpr ⟨hb, hi⟩, ?_⟩
      rintro (_ | (_ | j)) hj
      · exact ((hl.mp hj).ne hb).elim
      · exact ((hr.mp hj).ne hb.symm).elim
      · rw [ui _ ((hm j).mp hj).2]
    · refine ⟨some none, hr.mpr hb, ?_⟩
      rintro (_ | (_ | i)) hi
      · exact (hb.not_gt (hl.mp hi)).elim
      · rfl
      · exact (hb.ne' ((hm i).mp hi).1).elim
  let u : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let A : SurfaceCells (RealCell d) (Fin (Fintype.card I)) :=
    { dim := dim ∘ u
      embed := fun j => e.symm ∘ W (u j)
      embedding := fun j => e.symm.isEmbedding.comp (hw _)
      partition := by
        intro z
        obtain ⟨i, ⟨w, hwz⟩, ui⟩ := unique (e z)
        refine ⟨u.symm i, ?_, ?_⟩
        · change z ∈ range (e.symm ∘ W (u (u.symm i)))
          rw [u.apply_symm_apply]
          exact ⟨w, by simp [hwz]⟩
        · rintro j ⟨t, rfl⟩
          apply u.injective
          rw [u.apply_symm_apply]
          exact ui _ ⟨t, by simp⟩ }
  refine ⟨_, A, ?_, u.symm (some (some v)), ?_, ?_⟩
  · rw [SurfaceCells.euler, finsum_eq_sum_of_fintype]
    change ∑ j, SurfaceCells.sign (dim (u j)) = SurfaceCells.sign d
    rw [Equiv.sum_comp u (fun i => SurfaceCells.sign (dim i)),
      Fintype.sum_option, Fintype.sum_option]
    rw [SurfaceCells.euler, finsum_eq_sum_of_fintype] at hC
    change SurfaceCells.sign d + (SurfaceCells.sign d + ∑ i, SurfaceCells.sign (C.dim i)) = _
    rw [hC, hs, add_neg_cancel, add_zero]
  · change dim (u (u.symm _)) = 0
    rw [u.apply_symm_apply]
    exact hv
  · change e.symm (W (u (u.symm (some (some v)))) 0) = x
    rw [u.apply_symm_apply]
    change e.symm ((e x).1, C.point v) = x
    rw [hx]
    exact e.symm_apply_apply x

private theorem split_line (x : RealCell 1) : HasCellSplit 1 x :=
  split_layer (k := 0) (Fin.consEquivL ℝ (fun _ : Fin 1 => ℝ)).toHomeomorph.symm
    (by decide) split_vertex x

/-- Subdivide a point, line or plane so that the prescribed point is a vertex.
The alternating sum of the cells is unchanged. -/
theorem split_real_cell (d : Fin 3) (x : RealCell d) :
    ∃ (n : ℕ) (C : SurfaceCells (RealCell d) (Fin n)),
      C.euler = SurfaceCells.sign d ∧ ∃ i, C.dim i = 0 ∧ C.point i = x := by
  have hd : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hd with rfl | rfl | rfl
  · exact split_vertex x
  · exact split_line x
  · exact split_layer (d := 2) (k := 1)
      (Fin.consEquivL ℝ (fun _ : Fin 2 => ℝ)).toHomeomorph.symm (by decide) split_line x

end NonlinearBKNMorphism.Subexamples.MultiSection
