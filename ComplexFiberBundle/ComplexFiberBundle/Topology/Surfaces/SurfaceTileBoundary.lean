import ComplexFiberBundle.Topology.Surfaces.SurfaceFiniteDiskPartition

noncomputable section
open Set
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

private lemma between_ab {a b s : ℝ} (hab : a < b) (hs : s ∈ Ioo (0:ℝ) 1) :
    a + s*(b-a) ∈ Ioo a b :=
  ⟨lt_add_of_pos_right _ (mul_pos hs.1 (sub_pos.mpr hab)),
    by linarith only [mul_lt_of_lt_one_left (sub_pos.mpr hab) hs.2]⟩

private lemma reverse_unit {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    1-s ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hs.2],by linarith [hs.1]⟩

private lemma sideCoords_distinct {a b s t : ℝ} (hab : a < b)
    (hs : s ∈ Ioo (0:ℝ) 1) (i j : Fin 4)
    (h : sideCoords a b i s = sideCoords a b j t) : i = j := by
  have h₀ := between_ab hab hs
  have h₂ := between_ab hab (reverse_unit hs)
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    simp only [sideCoords] at hx hy
    linarith only [hx,hy,hab,h₀.1,h₀.2,h₂.1,h₂.2,hs.1,hs.2]

namespace Tile

variable {c : ℂ} {r : ℝ} {K : Set ℂ} (p : Tile)

def side (i : Fin 4) (s : ℝ) : ℂ := stripSide p.left p.right p.low p.high i s

/-- Only the two end fibers can collapse. -/
def sides : Set (Fin 4) := {i |
  (i = 1 → p.low p.right ≠ p.high p.right) ∧
  (i = 3 → p.low p.left ≠ p.high p.left)}

variable {p}

lemma Adapted.side_mem (h : p.Adapted c r K) (i : Fin 4)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : p.side i s ∈ frontier p.region :=
  (strip_frontier_iff h.lt h.lo h.hi h.between _).mpr ⟨i,s,hs,rfl⟩

lemma Adapted.side_region (h : p.Adapted c r K) (i : Fin 4)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : p.side i s ∈ p.region :=
  frontier_subset_iff_isClosed.mpr h.disk.1.isClosed (h.side_mem i hs)

lemma Adapted.side_primary (h : p.Adapted c r K) (i : Fin 4) :
    MapsTo (p.side i) (Icc 0 1) K ∨ ∀ s, (p.side i s).re = (p.side i 0).re := by
  fin_cases i
  · left
    intro s hs
    have hm := (h.side_region 0 hs).1
    change p.left + s*(p.right-p.left) ∈ Icc p.left p.right at hm
    simpa only [side,stripSide,sideCoords,stripParam,zero_mul,add_zero] using h.base_mem _ hm
  · exact Or.inr fun _ => rfl
  · left
    intro s hs
    have hm := (h.side_region 2 hs).1
    change p.left + (1-s)*(p.right-p.left) ∈ Icc p.left p.right at hm
    simpa only [side,stripSide,sideCoords,stripParam,one_mul,add_sub_cancel] using h.top_mem _ hm
  · exact Or.inr fun _ => rfl

lemma Adapted.side_injective (h : p.Adapted c r K) {i : Fin 4}
    (hi : i ∈ p.sides) : Function.Injective (p.side i) := by
  intro s t he
  have hx := congrArg Complex.re he
  have hy := congrArg Complex.im he
  have hl := (sub_pos.mpr h.lt).ne'
  fin_cases i
  · exact mul_right_cancel₀ hl (add_left_cancel
      (show p.left + s*(p.right-p.left) = p.left + t*(p.right-p.left) from hx))
  · exact mul_right_cancel₀ (sub_ne_zero.mpr (hi.1 rfl).symm) (add_left_cancel
      (show p.low p.right + s*(p.high p.right-p.low p.right) =
        p.low p.right + t*(p.high p.right-p.low p.right) from hy))
  · exact sub_right_inj.mp (mul_right_cancel₀ hl (add_left_cancel
      (show p.left + (1-s)*(p.right-p.left) = p.left + (1-t)*(p.right-p.left) from hx)))
  · exact sub_right_inj.mp (mul_right_cancel₀ (sub_ne_zero.mpr (hi.2 rfl).symm)
      (add_left_cancel (show p.low p.left + (1-s)*(p.high p.left-p.low p.left) =
        p.low p.left + (1-t)*(p.high p.left-p.low p.left) from hy)))

private lemma side_coords {a b : ℝ} {u v : ℝ → ℝ} {i j : Fin 4} {s t : ℝ}
    (hn : u (sideCoords a b i s).1 ≠ v (sideCoords a b i s).1)
    (he : stripSide a b u v i s = stripSide a b u v j t) :
    sideCoords a b i s = sideCoords a b j t := by
  have hx : (sideCoords a b i s).1 = (sideCoords a b j t).1 := congrArg Complex.re he
  have hy := congrArg Complex.im he
  simp only [stripSide,stripParam,← hx] at hy
  exact Prod.ext hx (mul_right_cancel₀ (sub_ne_zero.mpr hn.symm) (add_left_cancel hy))

lemma Adapted.side_unique (h : p.Adapted c r K) {i j : Fin 4} (hi : i ∈ p.sides)
    {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (he : p.side i s = p.side j t) : i = j := by
  refine sideCoords_distinct h.lt hs i j (t := t) (side_coords ?_ he)
  fin_cases i
  · exact (h.between _ (between_ab h.lt hs)).ne
  · exact hi.1 rfl
  · exact (h.between _ (between_ab h.lt (reverse_unit hs))).ne
  · exact hi.2 rfl

lemma side_join (p : Tile) (i : Fin 4) :
    p.side i 1 = p.side (i+1) 0 := stripSide_join _ _ _ _ _

lemma collapsed {i : Fin 4} (hi : i ∉ p.sides) :
    i+1 ∈ p.sides ∧ ∀ s, p.side i s = p.side (i+1) 0 := by
  have h₀ : (0 : Fin 4) ∈ p.sides := by simp [sides]
  have h₂ : (2 : Fin 4) ∈ p.sides := by simp [sides]
  have hc (s : ℝ) : p.side i s = p.side i 1 := by
    fin_cases i
    · exact (hi h₀).elim
    · have h : p.low p.right = p.high p.right := by simpa [sides] using hi
      simp [side,stripSide,sideCoords,stripParam,h]
    · exact (hi h₂).elim
    · have h : p.low p.left = p.high p.left := by simpa [sides] using hi
      simp [side,stripSide,sideCoords,stripParam,h]
  refine ⟨?_,fun s => (hc s).trans (p.side_join i)⟩
  fin_cases i
  · exact (hi h₀).elim
  · exact h₂
  · exact (hi h₂).elim
  · exact h₀

lemma Adapted.boundary (h : p.Adapted c r K) {z : ℂ} (hz : z ∈ frontier p.region) :
    ∃ i ∈ p.sides, ∃ s ∈ Icc (0:ℝ) 1, p.side i s = z := by
  obtain ⟨i,s,hs,rfl⟩ := (strip_frontier_iff h.lt h.lo h.hi h.between _).mp hz
  by_cases hi : i ∈ p.sides
  · exact ⟨i,hi,s,hs,rfl⟩
  · exact ⟨i+1,(collapsed hi).1,0,⟨le_rfl,zero_le_one⟩,((collapsed hi).2 s).symm⟩

end Tile

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {F : Set (Disk S)} {P : PatchTile S}

namespace PatchTile

/-- Traverse the lower graph, right fiber, upper graph and left fiber in
this order. Both endpoints are retained on each parametrized side. -/
def side (P : PatchTile S) (i : Fin 4) (s : ℝ) : S :=
  P.disk.coord.symm (P.tile.side i s)

def sides (P : PatchTile S) : Set (Fin 4) := P.tile.sides

theorem side_join (P : PatchTile S) (i : Fin 4) :
    P.side i 1 = P.side (i+1) 0 := congrArg P.disk.coord.symm (P.tile.side_join i)

theorem collapsed {i : Fin 4} (hi : i ∉ P.sides) :
    i+1 ∈ P.sides ∧ ∀ s, P.side i s = P.side (i+1) 0 :=
  ⟨(Tile.collapsed hi).1,fun s => congrArg P.disk.coord.symm ((Tile.collapsed hi).2 s)⟩

lemma Good.side_read (h : P.Good F) (i : Fin 4) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    P.disk.coord (P.side i s) = P.tile.side i s :=
  P.disk.coord.right_inv (h.fits (h.adapted.side_region i hs))

lemma Good.side_continuous (h : P.Good F) (i : Fin 4) :
    ContinuousOn (P.side i) (Icc 0 1) :=
  P.disk.coord.continuousOn_symm.comp
    (stripSide_continuous h.adapted.lt h.adapted.lo h.adapted.hi i)
    (fun _ hs => h.fits (h.adapted.side_region i hs))

lemma Good.side_inj (h : P.Good F) {i : Fin 4} (hi : i ∈ P.sides) :
    InjOn (P.side i) (Icc 0 1) := by
  intro s hs t ht he
  apply h.adapted.side_injective hi
  rw [← h.side_read i hs,← h.side_read i ht,he]

lemma Good.side_type (h : P.Good F) (i : Fin 4) :
    MapsTo (P.side i) (Icc 0 1) (skeleton F) ∨
      ∀ t ∈ Icc (0:ℝ) 1, (P.disk.coord (P.side i t)).re = (P.disk.coord (P.side i 0)).re := by
  rcases h.adapted.side_primary i with hm|hv
  · left
    intro s hs
    obtain ⟨y,⟨hy,hk⟩,he⟩ := hm hs
    unfold PatchTile.side
    rw [← he,P.disk.coord.left_inv hy.1]
    exact hk
  · right
    intro t ht
    rw [h.side_read i ht,h.side_read i (s := 0) ⟨le_rfl,zero_le_one⟩]
    exact hv t

lemma Good.side_disjoint (h : P.Good F) {i j : Fin 4} (hi : i ∈ P.sides) (hne : i ≠ j) :
    Disjoint (P.side i '' Ioo 0 1) (P.side j '' Icc 0 1) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
  apply hne
  refine h.adapted.side_unique hi hs (t := t) ?_
  rw [← h.side_read i (Ioo_subset_Icc_self hs),← h.side_read j ht,he]

lemma Good.frontier_eq [T2Space S] (h : P.Good F) :
    frontier P.area = ⋃ i ∈ P.sides, P.side i '' Icc 0 1 := by
  rw [frontier,h.compact.isClosed.closure_eq,h.interior_eq]
  ext y
  simp only [mem_sdiff,mem_iUnion,mem_image]
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,hn⟩
    have hf : z ∈ frontier P.tile.region := by
      rw [frontier,h.adapted.disk.2.1]
      exact ⟨subset_closure hz,fun h' => hn ⟨z,h',rfl⟩⟩
    obtain ⟨i,hi,s,hs,he⟩ := h.adapted.boundary hf
    exact ⟨i,hi,s,hs,congrArg P.disk.coord.symm he⟩
  · rintro ⟨i,hi,s,hs,rfl⟩
    refine ⟨⟨_,h.adapted.side_region i hs,rfl⟩,?_⟩
    rintro ⟨z,hz,he⟩
    have him : z ∈ interior P.tile.region := h.adapted.disk.2.1.symm ▸ hz
    have eq : P.tile.side i s = z :=
      (h.side_read i hs).symm.trans ((congrArg P.disk.coord he.symm).trans
        (P.disk.coord.right_inv (h.fits (interior_subset him))))
    exact (h.adapted.side_mem i hs).2 (eq.symm ▸ him)

end PatchTile

/-- Each patch has at most four nondegenerate sides. Their open parts miss
all other closed sides, even when a vertical fiber has collapsed. -/
theorem tileBoundary [T2Space S] (h : P.Good F) :
    ∃ (I : Set (Fin 4)) (f : Fin 4 → ℝ → S),
      (∀ i ∈ I, ContinuousOn (f i) (Icc 0 1) ∧ InjOn (f i) (Icc 0 1) ∧
        (MapsTo (f i) (Icc 0 1) (skeleton F) ∨
          ∀ t ∈ Icc (0:ℝ) 1, (P.disk.coord (f i t)).re = (P.disk.coord (f i 0)).re)) ∧
      (frontier P.area = ⋃ i ∈ I, f i '' Icc 0 1) ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f i '' Ioo 0 1) (f j '' Icc 0 1) :=
  ⟨P.sides,P.side,fun i hi => ⟨h.side_continuous i,h.side_inj hi,h.side_type i⟩,
    h.frontier_eq,fun _ hi _ _ hne => h.side_disjoint hi hne⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
