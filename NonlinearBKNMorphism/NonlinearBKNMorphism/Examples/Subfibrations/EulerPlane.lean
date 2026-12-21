import NonlinearBKNMorphism.Examples.Subfibrations.EulerLine

/-! Finite Euler integration on bounded open convex regions of the plane. -/

noncomputable section
open Set Filter Topology
open scoped Classical

namespace NonlinearBKNMorphism.Subexamples.MultiSection.Euler

structure Region (s : Set (ℝ × ℝ)) : Prop where
  isOpen : IsOpen s
  convex : Convex ℝ s
  bounded : ∃ K, IsCompact K ∧ s ⊆ K

theorem Region.inter {s t : Set (ℝ × ℝ)} (hs : Region s) (ht : Region t) : Region (s ∩ t) := by
  obtain ⟨K, hK, hsK⟩ := hs.bounded
  exact ⟨hs.isOpen.inter ht.isOpen, hs.convex.inter ht.convex, K, hK, inter_subset_left.trans hsK⟩

theorem Region.first {s : Set (ℝ × ℝ)} (hs : Region s) :
    IsOpen (Prod.fst '' s) ∧ Convex ℝ (Prod.fst '' s) ∧ BddBelow (Prod.fst '' s) := by
  obtain ⟨K, hK, hsK⟩ := hs.bounded
  exact ⟨isOpenMap_fst _ hs.isOpen, hs.convex.linear_image (LinearMap.fst ℝ ℝ ℝ),
    (hK.image continuous_fst).bddBelow.mono (image_mono hsK)⟩

def slice (s : Set (ℝ × ℝ)) (x : ℝ) := {y : ℝ | (x, y) ∈ s}

theorem Region.second {s : Set (ℝ × ℝ)} (hs : Region s) (x : ℝ) :
    IsOpen (slice s x) ∧ Convex ℝ (slice s x) ∧ BddBelow (slice s x) := by
  obtain ⟨K, hK, hsK⟩ := hs.bounded
  obtain ⟨a, ha⟩ := (hK.image continuous_snd).bddBelow
  refine ⟨hs.isOpen.preimage (continuous_const.prodMk continuous_id), ?_,
    a, fun y hy => ha ⟨(x, y), hsK hy, rfl⟩⟩
  intro y hy z hz a b ha hb hab
  have he : a • (x, y) + b • (x, z) = (x, a • y + b • z) := by
    apply Prod.ext
    · simp [← add_mul, hab]
    · rfl
  change (x, a • y + b • z) ∈ s
  rw [← he]
  exact hs.convex (show (x, y) ∈ s from hy) (show (x, z) ∈ s from hz) ha hb hab

theorem slice_weight (s : Set (ℝ × ℝ)) (x : ℝ) : weight (slice s x) = mark (Prod.fst '' s) x := by
  have he : (slice s x).Nonempty ↔ x ∈ Prod.fst '' s := by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(x,y), hy, rfl⟩
    · rintro ⟨⟨_,y⟩, hy, rfl⟩
      exact ⟨y, hy⟩
  simp only [weight, mark, he]

/-- On a finite family a single linear functional assigns one to each nonempty
bounded convex open set. This also applies to all nonempty finite intersections. -/
theorem plane {ι : Type*} [Finite ι] (U : ι → Set (ℝ × ℝ)) (h : ∀ i, Region (U i)) :
    ∃ L : Test (ℝ × ℝ), ∀ i, L (mark (U i)) = weight (U i) := by
  obtain ⟨P, hP⟩ := line (fun i => Prod.fst '' U i) (fun i => (h i).first.1)
    (fun i => (h i).first.2.1) (fun i => (h i).first.2.2)
  choose Q hQ using fun x => line (fun i => slice (U i) x) (fun i => ((h i).second x).1)
    (fun i => ((h i).second x).2.1) (fun i => ((h i).second x).2.2)
  let L : (ℝ × ℝ → ℤ) →ₗ[ℤ] (ℝ → ℤ) :=
    { toFun := fun f x => Q x (fun y => f (x, y))
      map_add' := fun f g => funext fun x => (Q x).map_add (fun y => f (x,y)) (fun y => g (x,y))
      map_smul' := fun a f => funext fun x => (Q x).map_smul a (fun y => f (x,y)) }
  refine ⟨P.comp L, fun i => ?_⟩
  have he : L (mark (U i)) = mark (Prod.fst '' U i) :=
    funext fun x => (hQ x i).trans (slice_weight _ _)
  rw [LinearMap.comp_apply, he, hP]
  simp [weight]

end NonlinearBKNMorphism.Subexamples.MultiSection.Euler
