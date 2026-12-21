import NonlinearBKNMorphism.Examples.Subfibrations.SignPatch
import NonlinearBKNMorphism.Examples.Subfibrations.FinitePartition
import NonlinearBKNMorphism.Examples.Subfibrations.VerticalCells
import NonlinearBKNMorphism.Geometry.Subfibrations.GraphCrossings

/-!
# Finite decompositions of bounded sets given by analytic inequalities

A finite box cover lets us use a different transverse direction on each
box. On a new box, cuts made by all earlier boxes are affine graphs in
the same coordinates. A finite cut in the horizontal variable orders
all these graphs. The remaining decomposition is by vertical strips.
-/

open Set Topology
namespace NonlinearBKNMorphism.Subexamples.MultiSection

theorem ordered_graph_cells {ι : Type*} [Finite ι] (g : ι → ℝ → ℝ)
    (A : Set Plane) {a b : ℝ} (hab : a ≤ b)
    (ha : ∀ i, AnalyticOnNhd ℝ (g i) (Icc a b))
    (hc : ∀ x ∈ A, x.1 ∈ Icc a b)
    (hm : ∀ x : Plane, x.1 ∈ Icc a b → ∀ y : Plane, y.1 ∈ Icc a b →
      SameSide g x y → (x ∈ A ↔ y ∈ A)) : Cellular A := by
  obtain ⟨n,I,hI,hd,ho⟩ := split_analytic_order g hab ha
  have hs (i : Fin n) : I i ⊆ Icc a b := by rw [← hI]; exact subset_iUnion _ _
  let C (i : Fin n) := {x : Plane | x.1 ∈ I i ∧ x ∈ A}
  have h (i : Fin n) : Cellular (C i) :=
    vertical_cells g A (I i) (ho i).1
      (fun j => (ha j).continuousOn.mono (hs i)) (ho i).2
      (fun x hx y hy h₁ h₂ => hm x (hs i hx) y (hs i hy) ⟨h₁,h₂⟩)
  have hd' : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (hd hij) hx.1 hy.1
  refine (Cellular.iUnion h hd').congr ?_
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact hi.2
  · intro hx
    have ht := hc x hx
    rw [← hI] at ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨i,hi,hx⟩

theorem SignPatch.cellular {A : Set Plane} (P : SignPatch A)
    {ι : Type*} [Finite ι] (B : ι → OpenRect) :
    Cellular {x | x ∈ A ∧ x ∈ P.box.area ∧ ∀ j, x ∉ (B j).area} := by
  let C := {x | x ∈ A ∧ x ∈ P.box.area ∧ ∀ j, x ∉ (B j).area}
  let g : Fin P.n ⊕ Fin 4 ⊕ (ι × Fin 4) → ℝ → ℝ :=
    Sum.elim P.graph (Sum.elim (P.box.lines P.r) (fun j => (B j.1).lines P.r j.2))
  let T := turn P.r
  have ha (i) : AnalyticOnNhd ℝ (g i) (Icc P.a P.b) := by
    rcases i with i | i | ⟨j,k⟩
    · exact P.analytic i
    · exact fun x _ => P.box.lines_analytic _ i x
    · exact fun x _ => (B j).lines_analytic _ k x
  have h : Cellular (T ⁻¹' C) := by
    refine ordered_graph_cells g _ P.le ha (fun x hx => P.inside x hx.2.1) ?_
    intro x _ y _ hxy
    have hi : T x ∈ P.box.area ↔ T y ∈ P.box.area := OpenRect.same P.pos
      ⟨fun i => hxy.1 (.inr (.inl i)),fun i => hxy.2 (.inr (.inl i))⟩
    have hj (j : ι) : T x ∈ (B j).area ↔ T y ∈ (B j).area := OpenRect.same P.pos
      ⟨fun k => hxy.1 (.inr (.inr (j,k))),fun k => hxy.2 (.inr (.inr (j,k)))⟩
    by_cases hx : T x ∈ P.box.area
    · have hA : T x ∈ A ↔ T y ∈ A := P.test _ hx _ (hi.mp hx)
        ⟨fun i => hxy.1 (.inl i),fun i => hxy.2 (.inl i)⟩
      exact and_congr hA (and_congr hi (forall_congr' fun j => not_congr (hj j)))
    · exact iff_of_false (fun h => hx h.2.1) (fun h => hx (hi.mpr h.2.1))
  have hm := h.image (f := T) (T.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal)
  exact hm.congr (T.surjective.image_preimage C)

/-- The signs need only describe the set locally on a compact set
containing it. Outside that compact set no regularity is assumed. -/
theorem cellular_of_signLocal {K A : Set Plane} (hk : IsCompact K) (ha : A ⊆ K)
    (hl : ∀ p ∈ K, SignLocal A p) : Cellular A := by
  choose P hp using fun p : K => (hl p p.property).patch
  refine cellular_compact_cover hk ha (fun p => (P p).box.area)
    (fun p => (P p).box.open_area)
    (fun p h => mem_iUnion.mpr ⟨⟨p,h⟩,hp ⟨p,h⟩⟩) ?_
  intro p J
  refine ((P p).cellular (fun j : J => (P j.val).box)).congr ?_
  ext x
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h j hj => h ⟨j,hj⟩, fun h j => h _ j.property⟩

end NonlinearBKNMorphism.Subexamples.MultiSection
