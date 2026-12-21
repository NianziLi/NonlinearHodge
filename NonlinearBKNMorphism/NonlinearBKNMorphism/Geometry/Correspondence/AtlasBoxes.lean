import NonlinearBKNMorphism.Geometry.Correspondence.AdaptedCoordinates

/-!
# A common open domain for local charts

A countable basis on the base is paired with disjoint balls in the unit
ball of the fiber model. Every local base neighborhood thus admits a
product chart on an open summand of the same domain.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Set TopologicalSpace Metric
open scoped Topology

universe u

private theorem fiber_balls (F : Type u) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [Nontrivial F] :
    ∃ (z : ℕ → F) (r : ℕ → ℝ), (∀ n, 0 < r n) ∧
      (∀ n, ball (z n) (r n) ⊆ ball (0 : F) 1) ∧
      ∀ i j, i ≠ j → Disjoint (ball (z i) (r i)) (ball (z j) (r j)) := by
  let d (n : ℕ) := (1 / 2 : ℝ) ^ (n + 1)
  let r (n : ℕ) := d n / 4
  have hd (n : ℕ) : 0 < d n := pow_pos (by norm_num) _
  have hanti : Antitone d :=
    fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right h 1)
  choose z hz using fun n => exists_norm_eq F (hd n).le
  have hdist (n : ℕ) : dist (z n) 0 = d n := by rw [dist_zero_right,hz]
  have hsep (i j : ℕ) (h : i < j) : Disjoint (ball (z i) (r i)) (ball (z j) (r j)) := by
    have hsmall : d j ≤ d i * (1 / 2) := by
      rw [show d i * (1 / 2) = d (i + 1) by unfold d; rw [pow_succ _ (i + 1)]]
      exact hanti (Nat.succ_le_of_lt h)
    have ht := dist_triangle (z i) (z j) 0
    rw [hdist,hdist] at ht
    apply ball_disjoint_ball
    unfold r
    linarith [hd i]
  refine ⟨z,r,fun n => div_pos (hd n) (by norm_num),?_,?_⟩
  · intro n
    apply ball_subset_ball'
    rw [hdist]
    have h : d n ≤ 1 / 2 := by simpa [d] using hanti (Nat.zero_le n)
    unfold r
    linarith
  · intro i j h
    rcases lt_or_gt_of_ne h with h | h
    · exact hsep i j h
    · exact (hsep j i h).symm

/-- One open domain with a separated product summand over arbitrarily small
neighborhoods of every point of the given open set. -/
theorem atlas_boxes {B F : Type u}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] [Nontrivial F]
    (D : Set B) (hD : IsOpen D) :
    ∃ U : TopologicalSpace.Opens (B × F), (↑U : Set (B × F)) ⊆ D ×ˢ Metric.ball (0 : F) 1 ∧
      ∀ b ∈ D, ∀ W : Set B, W ∈ 𝓝 b →
        ∃ (A : Set B) (z : F) (r : ℝ) (T : Set (B × F)),
          IsOpen A ∧ b ∈ A ∧ A ⊆ W ∧ 0 < r ∧ IsOpen T ∧
          Disjoint (A ×ˢ Metric.ball z r) T ∧ (↑U : Set (B × F)) = (A ×ˢ Metric.ball z r) ∪ T := by
  let _ := FiniteDimensional.proper_rclike ℂ B
  obtain ⟨q,hq⟩ := TopologicalSpace.exists_seq_basis B
  obtain ⟨z,r,hr,hsub,hsep⟩ := fiber_balls F
  let A (n : ℕ) := D ∩ q n
  let box (n : ℕ) := A n ×ˢ ball (z n) (r n)
  have hA (n : ℕ) : IsOpen (A n) := hD.inter (hq.isOpen (mem_range_self n))
  have ho (n : ℕ) : IsOpen (box n) := (hA n).prod isOpen_ball
  refine ⟨⟨⋃ n, box n,isOpen_iUnion ho⟩,?_,?_⟩
  · intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact ⟨hn.1.1,hsub n hn.2⟩
  intro b hb W hW
  obtain ⟨_,⟨i,rfl⟩,hi,hw⟩ := hq.mem_nhds_iff.mp hW
  let T := ⋃ j, ⋃ (_ : j ≠ i), box j
  have ht : IsOpen T := isOpen_iUnion fun j => isOpen_iUnion fun _ => ho j
  refine ⟨A i,z i,r i,T,hA i,⟨hb,hi⟩,fun _ hx => hw hx.2,hr i,ht,?_,?_⟩
  · apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    obtain ⟨h,h'⟩ := mem_iUnion.mp hj
    exact Set.disjoint_left.mp (hsep i j h.symm) hx.2 h'.2
  · change (⋃ n, box n) = box i ∪ T
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      by_cases h : j = i
      · exact Or.inl (h ▸ hj)
      · exact Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨h,hj⟩⟩)
    · rintro (hx | hx)
      · exact mem_iUnion.mpr ⟨i,hx⟩
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        obtain ⟨_,h⟩ := mem_iUnion.mp hj
        exact mem_iUnion.mpr ⟨j,h⟩

end NonlinearBKNMorphism.Graphs.Hamiltonian
