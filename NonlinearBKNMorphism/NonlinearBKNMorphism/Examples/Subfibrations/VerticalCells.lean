import NonlinearBKNMorphism.Examples.Subfibrations.VerticalStrips
import NonlinearBKNMorphism.Examples.Subfibrations.CellularSet

/-!
# Cylindrical cells for a finite family of ordered continuous graphs

A finite sign vector specifies a graph, an intervening strip, an outer
strip or the empty set. Equal graphs do not have to be removed first.
-/

noncomputable section
open Set Topology
namespace NonlinearBKNMorphism.Subexamples.MultiSection
namespace Vertical

variable {I : Set ℝ}

private theorem cellular_band (hi : (IsOpen I ∧ Convex ℝ I) ∨ I.Subsingleton)
    (hn : I.Nonempty) {f g : ℝ → ℝ}
    (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (hl : ∀ x ∈ I, 0 ≤ f x) (hr : ∀ x ∈ I, g x ≤ 1)
    (h : ∀ x ∈ I, f x < g x) : Cellular (band I f g) := by
  let e := bandHomeo hf hg hl hr h
  rcases hi with ho|hs
  · exact Cellular.of_plane (((openBase ho.1 ho.2 hn).prodCongr (Homeomorph.refl ℝ)).trans e)
  · obtain ⟨x,hx⟩ := hn
    let _ : Unique ↥I := ⟨⟨⟨x,hx⟩⟩,fun y => Subtype.ext (hs y.property hx)⟩
    exact Cellular.of_line ((Homeomorph.uniqueProd I ℝ).symm.trans e)

private theorem cellular_graph (hi : (IsOpen I ∧ Convex ℝ I) ∨ I.Subsingleton)
    (hn : I.Nonempty) {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    Cellular {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 = f p.1} := by
  rcases hi with ho|hs
  · let e : I ≃ₜ {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 = f p.1} :=
      { toFun := fun x => ⟨(x.val, f x.val), x.property, rfl⟩
        invFun := fun p => ⟨p.val.1, p.property.1⟩
        left_inv := fun _ => rfl
        right_inv := fun p => Subtype.ext (Prod.ext rfl p.property.2.symm)
        continuous_toFun := (continuous_subtype_val.prodMk hf.domRestrict).subtype_mk _
        continuous_invFun := continuous_subtype_val.fst.subtype_mk _ }
    exact Cellular.of_line ((openBase ho.1 ho.2 hn).trans e)
  · obtain ⟨x,hx⟩ := hn
    have he : {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 = f p.1} = {(x,f x)} := by
      ext ⟨y,z⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
      exact ⟨fun h => ⟨hs h.1 hx, h.2.trans (congrArg f (hs h.1 hx))⟩,
        by rintro ⟨rfl,rfl⟩; exact ⟨hx,rfl⟩⟩
    rw [he]
    exact Cellular.singleton _

variable {ι : Type*} [Finite ι] (g : ι → ℝ → ℝ)

def profile (p : ℝ × ℝ) : Set ι × Set ι :=
  ({i | p.2 < g i p.1}, {i | g i p.1 < p.2})

omit [Finite ι] in
theorem profile_iff {p q : ℝ × ℝ} :
    profile g p = profile g q ↔
      (∀ i, p.2 < g i p.1 ↔ q.2 < g i q.1) ∧
      (∀ i, g i p.1 < p.2 ↔ g i q.1 < q.2) := by
  rw [profile, profile, Prod.mk.injEq, Set.ext_iff, Set.ext_iff]
  rfl

variable (hc : ∀ i, ContinuousOn (g i) I)
  (ho : ∀ i j, ∀ x ∈ I, ∀ y ∈ I, (g i x < g j x ↔ g i y < g j y))
  {p : ℝ × ℝ}

include hc ho

private theorem lower (hp : p.1 ∈ I) :
    ∃ f : ℝ → ℝ, ContinuousOn f I ∧ (∀ x ∈ I, 0 ≤ f x) ∧
      (∀ x ∈ I, ∀ y, f x < height y ↔ ∀ i, g i p.1 < p.2 → g i x < y) ∧
      (∀ x ∈ I, ∀ j, p.2 < g j p.1 → f x < height (g j x)) ∧
      (∀ x ∈ I, f x < 1) := by
  let S := {i | g i p.1 < p.2}
  by_cases hn : S.Nonempty
  · classical
    let _ := Fintype.ofFinite ι
    let T := Finset.univ.filter (· ∈ S)
    have hm (i : ι) : i ∈ T ↔ i ∈ S := by simp [T]
    have ht : T.Nonempty := by
      obtain ⟨i,hi⟩ := hn
      exact ⟨i,(hm i).mpr hi⟩
    obtain ⟨i,hi',h'⟩ := Finset.exists_max_image T (fun j => g j p.1) ht
    have hi := (hm i).mp hi'
    have hmax := fun j (hj : j ∈ S) => h' j ((hm j).mpr hj)
    refine ⟨height ∘ g i, continuous_height.comp_continuousOn (hc i),
      fun x _ => (height_mem _).1.le, ?_, ?_, fun x _ => (height_mem _).2⟩
    · intro x hx y
      rw [Function.comp_apply, height_mono.lt_iff_lt]
      constructor
      · intro hy j hj
        have he : g j x ≤ g i x := le_of_not_gt (fun ht =>
          (not_lt_of_ge (hmax j hj)) ((ho i j x hx _ hp).mp ht))
        exact he.trans_lt hy
      · exact fun h => h i hi
    · intro x hx j hj
      exact height_mono ((ho i j _ hp _ hx).mp ((show g i p.1 < p.2 from hi).trans hj))
  · refine ⟨fun _ => 0, continuousOn_const, fun _ _ => le_rfl,
      fun _ _ y => ⟨fun _ i hi => (hn ⟨i,hi⟩).elim, fun _ => (height_mem y).1⟩,
      fun _ _ _ _ => (height_mem _).1, fun _ _ => zero_lt_one⟩

private theorem upper (hp : p.1 ∈ I) (f : ℝ → ℝ)
    (h₁ : ∀ x ∈ I, ∀ j, p.2 < g j p.1 → f x < height (g j x))
    (h₂ : ∀ x ∈ I, f x < 1) :
    ∃ v : ℝ → ℝ, ContinuousOn v I ∧ (∀ x ∈ I, v x ≤ 1) ∧
      (∀ x ∈ I, ∀ y, height y < v x ↔ ∀ i, p.2 < g i p.1 → y < g i x) ∧
      (∀ x ∈ I, f x < v x) := by
  let S := {i | p.2 < g i p.1}
  by_cases hn : S.Nonempty
  · classical
    let _ := Fintype.ofFinite ι
    let T := Finset.univ.filter (· ∈ S)
    have hm (i : ι) : i ∈ T ↔ i ∈ S := by simp [T]
    have ht : T.Nonempty := by
      obtain ⟨i,hi⟩ := hn
      exact ⟨i,(hm i).mpr hi⟩
    obtain ⟨i,hi',h'⟩ := Finset.exists_min_image T (fun j => g j p.1) ht
    have hi := (hm i).mp hi'
    have hmin := fun j (hj : j ∈ S) => h' j ((hm j).mpr hj)
    refine ⟨height ∘ g i, continuous_height.comp_continuousOn (hc i),
      fun x _ => (height_mem _).2.le, ?_, fun x hx => h₁ x hx i hi⟩
    intro x hx y
    rw [Function.comp_apply, height_mono.lt_iff_lt]
    constructor
    · intro hy j hj
      have he : g i x ≤ g j x := le_of_not_gt (fun ht =>
        (not_lt_of_ge (hmin j hj)) ((ho j i x hx _ hp).mp ht))
      exact hy.trans_le he
    · exact fun h => h i hi
  · exact ⟨fun _ => 1, continuousOn_const, fun _ _ => le_rfl,
      fun _ _ y => ⟨fun _ i hi => (hn ⟨i,hi⟩).elim, fun _ => (height_mem y).2⟩, h₂⟩

private theorem cellular_profile (hi : (IsOpen I ∧ Convex ℝ I) ∨ I.Subsingleton)
    (hp : p.1 ∈ I) : Cellular {q : ℝ × ℝ | q.1 ∈ I ∧ profile g p = profile g q} := by
  by_cases he : ∃ i, p.2 = g i p.1
  · obtain ⟨i,he⟩ := he
    have hh : {q : ℝ × ℝ | q.1 ∈ I ∧ profile g p = profile g q} =
        {q : ℝ × ℝ | q.1 ∈ I ∧ q.2 = g i q.1} := by
      ext q
      simp only [Set.mem_ofPred_eq, profile_iff, he]
      apply and_congr_right
      intro hq
      constructor
      · rintro ⟨h₁,h₂⟩
        exact le_antisymm (le_of_not_gt fun h => (lt_irrefl _) ((h₂ i).mpr h))
          (le_of_not_gt fun h => (lt_irrefl _) ((h₁ i).mpr h))
      · intro hq'
        rw [hq']
        exact ⟨fun j => ho i j _ hp _ hq, fun j => ho j i _ hp _ hq⟩
    rw [hh]
    exact cellular_graph hi ⟨_,hp⟩ (hc i)
  obtain ⟨f,hf,hl,hf',h₁,h₂⟩ := lower g hc ho hp
  obtain ⟨v,hv,hr,hv',hfv⟩ := upper g hc ho hp f h₁ h₂
  have hh : {q : ℝ × ℝ | q.1 ∈ I ∧ profile g p = profile g q} = band I f v := by
    ext q
    simp only [Set.mem_ofPred_eq, band, profile_iff, Set.mem_Ioo]
    apply and_congr_right
    intro hq
    rw [hf' _ hq, hv' _ hq]
    constructor
    · exact fun h => ⟨fun i => (h.2 i).mp, fun i => (h.1 i).mp⟩
    · rintro ⟨hl',hr'⟩
      refine ⟨fun i => ⟨hr' i, ?_⟩, fun i => ⟨hl' i, ?_⟩⟩
      · intro ht
        exact lt_of_le_of_ne (le_of_not_gt fun h => not_lt_of_ge ht.le (hl' i h))
          (fun h => he ⟨i,h⟩)
      · intro ht
        exact lt_of_le_of_ne (le_of_not_gt fun h => not_lt_of_ge ht.le (hr' i h))
          (fun h => he ⟨i,h.symm⟩)
  rw [hh]
  exact cellular_band hi ⟨_,hp⟩ hf hv hl hr hfv

end Vertical

open Vertical

/-- Decomposition by the signs of all vertical comparisons. -/
theorem vertical_cells {ι : Type*} [Finite ι] (g : ι → ℝ → ℝ) (A : Set (ℝ × ℝ))
    (I : Set ℝ) (hi : (IsOpen I ∧ Convex ℝ I) ∨ I.Subsingleton)
    (hc : ∀ i, ContinuousOn (g i) I)
    (ho : ∀ i j, ∀ x ∈ I, ∀ y ∈ I, (g i x < g j x ↔ g i y < g j y))
    (hm : ∀ p : ℝ × ℝ, p.1 ∈ I → ∀ q : ℝ × ℝ, q.1 ∈ I →
      (∀ i, p.2 < g i p.1 ↔ q.2 < g i q.1) →
      (∀ i, g i p.1 < p.2 ↔ g i q.1 < q.2) → (p ∈ A ↔ q ∈ A)) :
    Cellular {p : ℝ × ℝ | p.1 ∈ I ∧ p ∈ A} := by
  classical
  let C (s : Set ι × Set ι) := {p : ℝ × ℝ | p.1 ∈ I ∧ p ∈ A ∧ s = profile g p}
  have hall : {p : ℝ × ℝ | p.1 ∈ I ∧ p ∈ A} = ⋃ s, C s := by
    ext p
    simp [C]
  rw [hall]
  apply Cellular.iUnion
  · intro s
    rcases (C s).eq_empty_or_nonempty with he|⟨p,hp,hpa,hs⟩
    · rw [he]
      exact Cellular.empty
    have hcell : C s = {q : ℝ × ℝ | q.1 ∈ I ∧ profile g p = profile g q} := by
      ext q
      rw [hs]
      exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,
        (hm p hp q h.1 ((profile_iff g).mp h.2).1 ((profile_iff g).mp h.2).2).mp hpa,h.2⟩⟩
    rw [hcell]
    exact cellular_profile g hc ho hi hp
  · intro s t hst
    exact Set.disjoint_left.mpr (fun p hp hq => hst (hp.2.2.trans hq.2.2.symm))

end NonlinearBKNMorphism.Subexamples.MultiSection
