import ComplexFiberBundle.Topology.Surfaces.CommutatorPolygonVertexLink
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Hausdorff

namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

noncomputable section
open NzLean.HolomorphicConnections.PolygonFace
open scoped unitInterval

variable {g : ℕ} {D : Type}

/-- A pair is glued exactly on the diagonal, at vertices or along reversed sides. -/
def glued (e : Side g → I → D) (x y : D) : Prop :=
  x = y ∨ (∃ i j, x = e i 0 ∧ y = e j 0) ∨
    (∃ i t, x = e i t ∧ y = e (pairedSide i) (unitInterval.symm t))

private theorem glued_symm (e : Side g → I → D) {x y : D} (h : glued e x y) : glued e y x := by
  rcases h with rfl | ⟨i,j,rfl,rfl⟩ | ⟨i,t,rfl,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨j,i,rfl,rfl⟩)
  · exact Or.inr (Or.inr ⟨pairedSide i, unitInterval.symm t, rfl, by
      rw [pairedSide_involutive, unitInterval.symm_symm]⟩)

theorem glued_equivalence (e : Side g → I → D)
    (h1 : ∀ i, e i 1 = e (nextSide i) 0)
    (hi : ∀ i j s t, s ≠ 0 → s ≠ 1 → e i s = e j t → i = j ∧ s = t) :
    Equivalence (glued e) := by
  refine ⟨fun _ => Or.inl rfl, fun h => glued_symm e h, ?_⟩
  intro x y z hxy hyz
  have hyx := glued_symm e hxy
  by_cases hv : ∃ i, y = e i 0
  · have vert (w : D) (hw : glued e y w) : ∃ j, w = e j 0 := by
      rcases hw with hw | ⟨i,j,_,hw⟩ | ⟨i,t,he,rfl⟩
      · exact hw ▸ hv
      · exact ⟨j,hw⟩
      · by_cases h0 : t = 0
        · rw [h0, unitInterval.symm_zero]
          exact ⟨_, h1 _⟩
        by_cases ht : t = 1
        · rw [ht, unitInterval.symm_one]
          exact ⟨_, rfl⟩
        obtain ⟨j,hj⟩ := hv
        exact False.elim (h0 (hi i j t 0 h0 ht (he.symm.trans hj)).2)
    obtain ⟨i,hx⟩ := vert x hyx
    obtain ⟨j,hz⟩ := vert z hyz
    exact Or.inr (Or.inl ⟨i,j,hx,hz⟩)
  · rcases hyx with rfl | ⟨i,_,hy,_⟩ | ⟨i,s,hs,hx⟩
    · exact hyz
    · exact False.elim (hv ⟨i,hy⟩)
    rcases hyz with rfl | ⟨j,_,hy,_⟩ | ⟨j,t,ht,hz⟩
    · exact hxy
    · exact False.elim (hv ⟨j,hy⟩)
    have hs0 : s ≠ 0 := fun h => hv ⟨i,h ▸ hs⟩
    have hs1 : s ≠ 1 := fun h => hv ⟨nextSide i,hs.trans (h.symm ▸ h1 i)⟩
    obtain ⟨rfl,rfl⟩ := hi i j s t hs0 hs1 (hs.symm.trans ht)
    exact Or.inl (hx.trans hz.symm)

theorem glued_iff (hg : 1 ≤ g) (e : Side g → I → D)
    (h1 : ∀ i, e i 1 = e (nextSide i) 0)
    (hi : ∀ i j s t, s ≠ 0 → s ≠ 1 → e i s = e j t → i = j ∧ s = t)
    (x y : D) :
    Quot.mk (sideIdentification e) x = Quot.mk (sideIdentification e) y ↔ glued e x y := by
  constructor
  · let S : Setoid D := ⟨glued e, glued_equivalence e h1 hi⟩
    let f : Quot (sideIdentification e) → Quotient S := Quot.lift (Quotient.mk S) (by
      rintro _ _ ⟨i,t,u,hu,rfl,rfl⟩
      have he : u = unitInterval.symm t := Subtype.ext hu
      apply Quotient.sound
      exact Or.inr (Or.inr ⟨i,t,rfl,congrArg (e (pairedSide i)) he⟩))
    intro h
    have hq : Quotient.mk S x = Quotient.mk S y := congrArg f h
    exact Quotient.exact hq
  · rintro (rfl | ⟨i,j,rfl,rfl⟩ | ⟨i,t,rfl,rfl⟩)
    · rfl
    · exact vertexImages hg (fun k => e k 0) e (fun _ => rfl) h1 i j
    · exact Quot.sound (show sideIdentification e _ _ from ⟨i,t,unitInterval.symm t,rfl,rfl,rfl⟩)

variable [TopologicalSpace D] [CompactSpace D] [T2Space D]

theorem glued_t2 (hg : 1 ≤ g) (e : Side g → I → D)
    (h1 : ∀ i, e i 1 = e (nextSide i) 0)
    (hi : ∀ i j s t, s ≠ 0 → s ≠ 1 → e i s = e j t → i = j ∧ s = t)
    (hc : ∀ i, Continuous (e i)) :
    T2Space (Quot (sideIdentification e)) := by
  let q := Quot.mk (sideIdentification e)
  let R := {p : D × D | q p.1 = q p.2}
  have hr : IsClosed R := by
    let E (i : Side g) := fun t : I => (e i t, e (pairedSide i) (unitInterval.symm t))
    have heq : R = Set.diagonal D ∪
        ((⋃ i : Side g, ⋃ j : Side g, {(e i 0, e j 0)}) ∪
          (⋃ i : Side g, Set.range (E i))) := by
      ext ⟨x,y⟩
      change q x = q y ↔ _
      simp only [q, glued_iff hg e h1 hi, glued, Set.mem_union, Set.mem_diagonal_iff,
        Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_range, E, Prod.mk.injEq]
      apply or_congr_right
      apply or_congr_right
      exact exists_congr fun _ => exists_congr fun _ => and_congr eq_comm eq_comm
    rw [heq]
    refine isClosed_diagonal.union (IsClosed.union ?_ ?_)
    · exact isClosed_iUnion_of_finite (fun _ => isClosed_iUnion_of_finite (fun _ => isClosed_singleton))
    · apply isClosed_iUnion_of_finite
      intro i
      have hc' : Continuous (E i) :=
        (hc i).prodMk ((hc (pairedSide i)).comp unitInterval.continuous_symm)
      exact (isCompact_range hc').isClosed
  have hq : Topology.IsQuotientMap q := isQuotientMap_quot_mk
  have hproper : IsProperMap q := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hq.continuous,?_,?_⟩
    · intro s hs
      rw [← hq.isClosed_preimage]
      have heq : q ⁻¹' (q '' s) = Prod.snd '' (R ∩ Prod.fst ⁻¹' s) := by
        ext y
        constructor
        · rintro ⟨x,hx,he⟩
          exact ⟨(x,y),⟨he,hx⟩,rfl⟩
        · rintro ⟨⟨x,y⟩,⟨he,hx⟩,rfl⟩
          exact ⟨x,hx,he⟩
      rw [heq]
      exact ((hr.inter (hs.preimage continuous_fst)).isCompact.image continuous_snd).isClosed
    · intro y
      obtain ⟨x,rfl⟩ := hq.surjective y
      exact (hr.preimage (continuous_id.prodMk (continuous_const (y := x)))).isCompact
  rw [t2_iff_isClosed_diagonal]
  have hd : Set.diagonal (Quot (sideIdentification e)) = Prod.map q q '' R := by
    ext ⟨a,b⟩
    constructor
    · change a = b → _
      rintro rfl
      obtain ⟨x,rfl⟩ := hq.surjective a
      exact ⟨(x,x),rfl,rfl⟩
    · rintro ⟨⟨x,y⟩,he,hxy⟩
      rw [← hxy]
      exact he
  rw [hd]
  exact (hproper.prodMap hproper).isClosedMap _ hr

end
end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

