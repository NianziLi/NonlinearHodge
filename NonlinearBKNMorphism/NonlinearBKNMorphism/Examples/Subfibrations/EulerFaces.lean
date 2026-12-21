import NonlinearBKNMorphism.Examples.Subfibrations.EulerCover

/-! Lifting nonempty faces of the nerve. A face with more than one
vertex is contained in an ordinary disk, so its inverse sheets are
connected intersections of the original inverse sheets. -/

noncomputable section
open Set Filter Topology
open scoped Manifold Classical

namespace NonlinearBKNMorphism.Subexamples.MultiSection.Euler

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    {A : CoreAtlas M} {B : CoreAtlas S} {π : M → S} {U W : Set S} {s : S}

omit [TopologicalSpace S] in
theorem Sheets.contains (D : Sheets A π U s) {i} {x : M} (hx : x ∈ D.v i) : π x ∈ U :=
  by rw [← D.maps i]; exact mem_image_of_mem π hx

omit [TopologicalSpace S] in
theorem Sheets.one_sheet (D : Sheets A π U s) {T : Set M} (ht : IsPreconnected T)
    (hne : T.Nonempty) (h : ∀ x ∈ T, π x ∈ U) : ∃ i, T ⊆ D.v i := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,hi⟩ := D.cover x (h x hx)
  let V := ⋃ j, ⋃ (_ : j ≠ i), D.v j
  have hv : IsOpen V := isOpen_iUnion fun j => isOpen_iUnion fun _ => (D.good j).isOpen
  have hd : Disjoint (D.v i) V := disjoint_iUnion_right.mpr fun j =>
    disjoint_iUnion_right.mpr fun hj => D.disjoint (Ne.symm hj)
  refine ⟨i, ht.subset_left_of_subset_union (D.good i).isOpen hv hd ?_ ⟨x,hx,hi⟩⟩
  intro y hy
  obtain ⟨j,hj⟩ := D.cover y (h y hy)
  by_cases he : j = i
  · exact Or.inl (he ▸ hj)
  · exact Or.inr (mem_iUnion₂.mpr ⟨j,he,hj⟩)

private theorem connected_sheet (ho : IsOpenMap π) {V : Set M} (hv : IsOpen V)
    (hi : InjOn π V) (hm : U ⊆ π '' V) (hc : IsPreconnected U) :
    IsPreconnected (V ∩ π ⁻¹' U) := by
  let f := fun x : V => π x.val
  have hi' : Function.Injective f := fun x y h => Subtype.ext (hi x.property y.property h)
  have ho' : IsOpenMap f := ho.comp hv.isOpenMap_subtype_val
  have hm' : U ⊆ range f := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hm hx
    exact ⟨⟨y,hy⟩,rfl⟩
  have he : (Subtype.val : V → M) '' (f ⁻¹' U) = V ∩ π ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx,hy⟩
      exact ⟨⟨x,hx⟩,hy,rfl⟩
  rw [← he]
  exact (hc.preimage_of_isOpenMap hi' ho' hm').image _ continuous_subtype_val.continuousOn

variable [ChartedSpace ℂ M] [ChartedSpace ℂ S]

namespace DiskCover

variable (D : DiskCover A B π)

private theorem cut_good (ho : IsOpenMap π) (t : Finset (Set S))
    (hs : s ∉ curveBranchValues π) (hw : piece t ⊆ D.u s)
    (hne : (piece t).Nonempty) (hg : B.Good (piece t)) (ht : ∀ V ∈ t, ∃ r, D.u r = V)
    (i : π ⁻¹' {s}) : A.Good ((D.sheets s).v i ∩ π ⁻¹' piece t) := by
  let V := (D.sheets s).v i
  let T := V ∩ π ⁻¹' piece t
  have hm : piece t ⊆ π '' V := by rwa [show π '' V = _ from (D.sheets s).maps i]
  have hc : IsPreconnected T :=
    connected_sheet ho ((D.sheets s).good i).isOpen (D.injective s hs i) hm hg.connected
  have hn : T.Nonempty := by
    obtain ⟨y,hy⟩ := hne
    obtain ⟨x,hx,rfl⟩ := hm hy
    exact ⟨x,hx,hy⟩
  have aux (L : Set S) (hL : L ∈ t) : ∃ R : Set M, A.Good R ∧ T ⊆ R ∧ R ⊆ π ⁻¹' L := by
    obtain ⟨r,rfl⟩ := ht L hL
    obtain ⟨j,hj⟩ := (D.sheets r).one_sheet hc hn
      (fun x hx => mem_iInter₂.mp (show π x ∈ piece t from hx.2) (D.u r) hL)
    exact ⟨_,(D.sheets r).good j,hj,fun _ hy => (D.sheets r).contains hy⟩
  choose! R hR hTR hRL using aux
  have H (w : Finset (Set S)) (hwt : w ⊆ t) : A.Good (V ∩ ⋂ L ∈ w, R L) := by
    induction w using Finset.induction_on with
    | empty => simpa [V] using (D.sheets s).good i
    | @insert L w _ ih =>
      obtain ⟨hL,hw⟩ := Finset.insert_subset_iff.mp hwt
      have he : V ∩ (⋂ Z ∈ insert L w, R Z) = (V ∩ ⋂ Z ∈ w, R Z) ∩ R L := by
        ext x
        simp only [mem_inter_iff, mem_iInter, Finset.mem_insert, or_imp,
          forall_and, forall_eq]
        tauto
      rw [he]
      exact (ih hw).inter (hR L hL)
  have he : T = V ∩ ⋂ L ∈ t, R L := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1,mem_iInter₂.mpr fun L hL => hTR L hL hx⟩
    · rintro ⟨hx,hy⟩
      exact ⟨hx,mem_iInter₂.mpr fun L hL => hRL L hL (mem_iInter₂.mp hy L hL)⟩
  change A.Good T
  rw [he]
  exact H t (Finset.Subset.refl _)

theorem face (ho : IsOpenMap π) (t : Finset (Set S)) (ht : ∀ V ∈ t, ∃ r, D.u r = V)
    (ht' : t.Nonempty) (hg : B.Good (piece t)) (hne : (piece t).Nonempty) :
    ∃ s : S, (∀ b ∈ curveBranchValues π, b ∈ piece t ↔ b = s) ∧
      Nonempty (Sheets A π (piece t) s) := by
  have mem {Z} (hz : Z ∈ t) : piece t ⊆ Z := fun _ hx => mem_iInter₂.mp hx Z hz
  by_cases h : ∃ s, D.u s ∈ t ∧ s ∉ curveBranchValues π
  · obtain ⟨s,hs,hreg⟩ := h
    have hw := mem hs
    refine ⟨s,?_,⟨⟨fun i => (D.sheets s).v i ∩ π ⁻¹' piece t,
      D.cut_good ho t hreg hw hne hg ht,?_,?_,?_⟩⟩⟩
    · intro b hb
      exact ⟨fun h => D.single s b hb (hw h),fun he => (hreg (he ▸ hb)).elim⟩
    · intro i j hij
      exact ((D.sheets s).disjoint hij).mono inter_subset_left inter_subset_left
    · intro i
      ext y
      constructor
      · rintro ⟨x,⟨_,hm⟩,rfl⟩
        exact hm
      · intro hy
        obtain ⟨x,hx,rfl⟩ := (show y ∈ π '' (D.sheets s).v i by rw [(D.sheets s).maps]; exact hw hy)
        exact ⟨x,⟨hx,hy⟩,rfl⟩
    · intro x hx
      obtain ⟨i,hi⟩ := (D.sheets s).cover x (hw hx)
      exact ⟨i,hi,hx⟩
  · obtain ⟨V,hV⟩ := ht'
    obtain ⟨s,rfl⟩ := ht V hV
    have br (r : S) (hr : D.u r ∈ t) : r ∈ curveBranchValues π := by
      by_contra hn
      exact h ⟨r,hr,hn⟩
    have he : piece t = D.u s := by
      refine Subset.antisymm (mem hV) (fun y hy => mem_iInter₂.mpr ?_)
      intro Z hz
      obtain ⟨r,rfl⟩ := ht Z hz
      have he : s = r := by
        by_contra hsr
        obtain ⟨z,hz'⟩ := hne
        exact disjoint_left.mp (D.separate s (br _ hV) r (br _ hz) hsr)
          (mem hV hz') (mem hz hz')
      rwa [← he]
    rw [he]
    exact ⟨s,fun b hb => ⟨D.single s b hb,fun he => he.symm ▸ D.center s⟩,⟨D.sheets s⟩⟩

theorem cover_faces [CompactSpace S] (ho : IsOpenMap π) (D : DiskCover A B π) :
    ∃ F : Finset (Set S), total F = univ ∧ (∀ U ∈ F, B.Good U) ∧
      ∀ U ∈ meets F, U.Nonempty → ∃ s : S, (∀ b ∈ curveBranchValues π, b ∈ U ↔ b = s) ∧
        Nonempty (Sheets A π U s) := by
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover D.u (fun s => (D.good s).isOpen)
    (fun x _ => mem_iUnion.mpr ⟨x,D.center x⟩)
  have hg : ∀ U ∈ I.image D.u, B.Good U := by
    intro U h
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
    exact D.good s
  refine ⟨I.image D.u, eq_univ_of_univ_subset (by simpa [total] using hI), hg, ?_⟩
  intro U hu hn
  have hgu := B.rule.good_meets hg U hu
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨hsub,ht'⟩ := mem_faces.mp ht
  apply D.face ho t _ ht' hgu hn
  intro V hV
  obtain ⟨r,_,he⟩ := Finset.mem_image.mp (hsub hV)
  exact ⟨r,he⟩

end DiskCover
end NonlinearBKNMorphism.Subexamples.MultiSection.Euler
