import NonlinearBKNMorphism.Examples.Subfibrations.EulerLine

/-!
Finite gluing by inclusion and exclusion. A cover is treated as a family of
actual subsets. An Euler evaluation on its nonempty intersections determines
the alternating count of its nerve.
-/

noncomputable section
open Set
open scoped Classical

namespace NonlinearBKNMorphism.Subexamples.MultiSection.Euler

variable {X : Type*}

def cut (U : Set X) : (X → ℤ) →ₗ[ℤ] (X → ℤ) :=
  { toFun := fun f => f * mark U
    map_add' := fun f g => add_mul f g _
    map_smul' := fun a f => smul_mul_assoc a f _ }

@[simp] theorem cut_mark (U V : Set X) : cut U (mark V) = mark (V ∩ U) := by
  funext x
  change mark V x * mark U x = _
  by_cases h : x ∈ V <;> simp [mark, h]

def piece (t : Finset (Set X)) : Set X := ⋂ U ∈ t, U

def faces (F : Finset (Set X)) := F.powerset.filter (·.Nonempty)

def meets (F : Finset (Set X)) : Finset (Set X) := (faces F).image piece

def total (F : Finset (Set X)) : Set X := ⋃ U ∈ F, U

def nerve (F : Finset (Set X)) : ℤ :=
  ∑ t ∈ faces F, (-1 : ℤ) ^ (t.card + 1) • weight (piece t)

@[simp] theorem mem_faces {F t : Finset (Set X)} : t ∈ faces F ↔ t ⊆ F ∧ t.Nonempty := by
  simp [faces]

theorem mem_meets {F : Finset (Set X)} {U : Set X} (h : U ∈ F) : U ∈ meets F :=
  Finset.mem_image.mpr ⟨{U}, by simp [h], by simp [piece]⟩

theorem meets_inter {F : Finset (Set X)} {U V : Set X} (hU : U ∈ meets F)
    (hV : V ∈ meets F) : U ∩ V ∈ meets F := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hU
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hV
  obtain ⟨hsF, hn⟩ := mem_faces.mp hs
  refine Finset.mem_image.mpr ⟨s ∪ t, mem_faces.mpr ⟨Finset.union_subset hsF (mem_faces.mp ht).1,
    hn.mono Finset.subset_union_left⟩, ?_⟩
  ext x
  simp [piece, or_imp, forall_and]

theorem mark_total (F : Finset (Set X)) :
    mark (total F) = ∑ t ∈ faces F, (-1 : ℤ) ^ (t.card + 1) • mark (piece t) := by
  funext x
  simpa only [mark, total, piece, faces, indicator, id_eq, Finset.sum_apply,
    Pi.smul_apply] using! Finset.indicator_biUnion_eq_sum_powerset F id (fun _ => (1 : ℤ)) x

theorem eval_total {F : Finset (Set X)} {L : Test X}
    (h : ∀ U ∈ meets F, L (mark U) = weight U) : L (mark (total F)) = nerve F := by
  rw [mark_total, map_sum]
  exact Finset.sum_congr rfl fun t ht => by
    rw [map_smul, h _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩)]

theorem agree_total {F : Finset (Set X)} {L K : Test X}
    (h : ∀ U ∈ meets F, L (mark U) = K (mark U)) :
    L (mark (total F)) = K (mark (total F)) := by
  rw [mark_total, map_sum, map_sum]
  exact Finset.sum_congr rfl fun t ht => by
    rw [map_smul, map_smul, h _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩)]

/-- A family of patches for which a single patch admits Euler evaluation
on each finite family of intersections with other patches. -/
structure LocalRule (X : Type*) where
  good : Set X → Prop
  inter : ∀ {U V}, good U → good V → good (U ∩ V)
  localTest : ∀ U, good U → ∀ F : Finset (Set X), (∀ V ∈ F, good V) →
    ∃ L : Test X, ∀ V ∈ F, L (mark (U ∩ V)) = weight (U ∩ V)

namespace LocalRule

variable (R : LocalRule X) {F : Finset (Set X)}

theorem good_meets (h : ∀ U ∈ F, R.good U) : ∀ V ∈ meets F, R.good V := by
  intro V hV
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hV
  obtain ⟨htF, ht⟩ := mem_faces.mp ht
  clear ‹t ∈ faces F›
  clear hV
  induction t using Finset.induction_on with
  | empty => simp at ht
  | @insert U t _ ih =>
    obtain ⟨hU, hs⟩ := Finset.insert_subset_iff.mp htF
    by_cases he : t.Nonempty
    · rw [show piece (insert U t) = U ∩ piece t by ext x; simp [piece]]
      exact R.inter (h U hU) (ih hs he)
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      simpa [piece] using h U hU

/-- Gluing does not require the chosen patches to cover the space. -/
theorem test (h : ∀ U ∈ F, R.good U) : ∃ L : Test X, ∀ U ∈ F, L (mark U) = weight U := by
  choose P hP using fun U (hu : U ∈ meets F) =>
    R.localTest U (R.good_meets h U hu) F h
  have H (t) (ht : t ∈ faces F) : piece t ∈ meets F :=
    Finset.mem_image.mpr ⟨t, ht, rfl⟩
  let T := (faces F).attach
  let L : Test X := ∑ t ∈ T, (-1 : ℤ) ^ (t.val.card + 1) •
    (P _ (H _ t.property)).comp (cut (piece t.val))
  refine ⟨L, fun U hU => ?_⟩
  obtain ⟨Q, hQ⟩ := R.localTest U (h U hU) (meets F) (R.good_meets h)
  have e : U ∩ total F = U :=
    inter_eq_left.mpr (fun x hx => mem_iUnion₂.mpr ⟨U, hU, hx⟩)
  have hc : Q (cut U (mark (total F))) = weight U := by
    rw [cut_mark, inter_comm, e]
    simpa using hQ U (mem_meets hU)
  rw [← hc, mark_total, map_sum, map_sum, ← Finset.sum_attach]
  unfold L
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, cut_mark, inter_comm, hP _ _ _ hU,
    map_smul, map_smul, cut_mark, inter_comm, hQ _ (H _ t.property), inter_comm]

theorem equal {G : Finset (Set X)} (hF : ∀ U ∈ F, R.good U) (hG : ∀ U ∈ G, R.good U)
    (he : total F = total G) : nerve F = nerve G := by
  obtain ⟨L, hL⟩ := R.test (F := meets F ∪ meets G) (fun U hu =>
    (Finset.mem_union.mp hu).elim (R.good_meets hF U) (R.good_meets hG U))
  rw [← eval_total (F := F) (L := L) (fun U hu => hL U (Finset.mem_union_left _ hu)),
    ← eval_total (F := G) (L := L) (fun U hu => hL U (Finset.mem_union_right _ hu)), he]

end LocalRule
end NonlinearBKNMorphism.Subexamples.MultiSection.Euler
