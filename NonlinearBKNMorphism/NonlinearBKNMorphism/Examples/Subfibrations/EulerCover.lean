import NonlinearBKNMorphism.Examples.Subfibrations.EulerSheet

/-! A finite disk cover adapted to the branch values and its inverse sheets. -/

noncomputable section
open Set Filter Topology Metric
open scoped Manifold Classical

namespace NonlinearBKNMorphism.Subexamples.MultiSection.Euler

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]

/-- A decomposition of a preimage into admissible disjoint sheets, indexed
by a distinguished fiber. Injectivity is not required at a branch point. -/
structure Sheets (A : CoreAtlas M) (π : M → S) (U : Set S) (s : S) where
  v : (π ⁻¹' {s}) → Set M
  good : ∀ i, A.Good (v i)
  disjoint : Pairwise (fun i j => Disjoint (v i) (v j))
  maps : ∀ i, π '' v i = U
  cover : ∀ x, π x ∈ U → ∃ i, x ∈ v i

variable [ChartedSpace ℂ M] [ChartedSpace ℂ S]

structure DiskCover (A : CoreAtlas M) (B : CoreAtlas S) (π : M → S) where
  u : S → Set S
  center : ∀ s, s ∈ u s
  good : ∀ s, B.Good (u s)
  sheets : ∀ s, Sheets A π (u s) s
  injective : ∀ s, s ∉ curveBranchValues π → ∀ i, InjOn π ((sheets s).v i)
  single : ∀ s, ∀ b ∈ curveBranchValues π, b ∈ u s → b = s
  separate : ∀ s ∈ curveBranchValues π, ∀ t ∈ curveBranchValues π, s ≠ t →
    Disjoint (u s) (u t)

variable [IsManifold 𝓘(ℂ,ℂ) 1 M] [IsManifold 𝓘(ℂ,ℂ) 1 S] [T2Space M] [T2Space S]
    [CompactSpace M] [ConnectedSpace M] [ConnectedSpace S] {π : M → S}
    {A : CoreAtlas M} {B : CoreAtlas S}

private theorem local_sheets (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) (hne : ∃ x y, π x ≠ π y)
    (hA : A.Preferred) (hB : B.Preferred) (s : S) {W : Set S} (hw : W ∈ 𝓝 s) :
    ∃ U, s ∈ U ∧ U ⊆ W ∧ B.Good U ∧ ∃ D : Sheets A π U s,
      s ∉ curveBranchValues π → ∀ i, InjOn π (D.v i) := by
  obtain ⟨ho,_,hf⟩ := finite_curve_map hπ hne
  let _ : Finite (π ⁻¹' {s}) := (hf s).to_subtype
  obtain ⟨V,hV,hd⟩ := (hf s).t2_separation
  have aux (i : π ⁻¹' {s}) : ∃ D : Set M, IsOpen D ∧ i.val ∈ D ∧ D ⊆ V i.val ∧
      (s ∉ curveBranchValues π → InjOn π D) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), A.Good (D ∩ π ⁻¹' coordDisk s r) := by
    have hi : π i.val = s := i.property
    have h : ∃ T ∈ 𝓝 i.val, T ⊆ V i.val ∧ (s ∉ curveBranchValues π → InjOn π T) := by
      have hv := (hV i.val).2.mem_nhds (hV i.val).1
      by_cases hreg : s ∉ curveBranchValues π
      · obtain ⟨e,he,heq⟩ := (unramified_iff_local hπ i.val).mp
          ((curveBranchValues_iff s).mp hreg i.val hi) _ (mem_singleton _)
        exact ⟨V i.val ∩ e.source,inter_mem hv (e.open_source.mem_nhds he),
          inter_subset_left, by
            intro _ x hx y hy hxy
            exact e.injOn hx.2 hy.2 ((congrFun heq x).symm.trans (hxy.trans (congrFun heq y)))⟩
      · exact ⟨_,hv,Subset.rfl,fun h => (hreg h).elim⟩
    obtain ⟨T,hT,ht,hinj⟩ := h
    obtain ⟨D,hop,hm,hs,hg⟩ := good_sheet hπ ho hA hT
    rw [hi] at hg
    exact ⟨D,hop,hm,hs.trans ht,fun h => (hinj h).mono hs,hg⟩
  choose D hdo hm hsub hinj hgood using aux
  let H := ⋃ i, D i
  have hclosed : IsClosed (π '' Hᶜ) :=
    ((isOpen_iUnion hdo).isClosed_compl.isCompact.image hπ.continuous).isClosed
  have havoid : s ∈ (π '' Hᶜ)ᶜ := by
    rintro ⟨x,hx,he⟩
    exact hx (mem_iUnion.mpr ⟨⟨x,he⟩,hm _⟩)
  have hmaps : ∀ᶠ t in 𝓝 s, ∀ i, t ∈ π '' D i :=
    eventually_all.mpr fun i => (ho _ (hdo i)).eventually_mem ⟨i.val, hm i, i.property⟩
  have Hs : ∀ᶠ t in 𝓝 s, t ∈ W ∧ t ∈ (π '' Hᶜ)ᶜ ∧ ∀ i, t ∈ π '' D i :=
    Eventually.and hw ((hclosed.isOpen_compl.eventually_mem havoid).and hmaps)
  let c := chartAt ℂ s
  have hs : s ∈ c.source := mem_chart_source _ _
  have near := disks_in ((c.tendsto_symm hs).eventually Hs)
  obtain ⟨r,hr,hu,hg,he⟩ := ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
    ((CoreAtlas.chart_disks hB s).and ((eventually_all.mpr hgood).and near))).exists
  let U := coordDisk s r
  have hU (t : S) (ht : t ∈ U) : t ∈ W ∧ t ∈ (π '' Hᶜ)ᶜ ∧ ∀ i, t ∈ π '' D i := by
    obtain ⟨y,hy,rfl⟩ := ht
    exact he hy
  refine ⟨U,⟨_,mem_ball_self hr,c.left_inv hs⟩,fun t ht => (hU t ht).1,hu,
    ⟨fun i => D i ∩ π ⁻¹' U,hg,?_,?_,?_⟩,fun h i => (hinj i h).mono inter_subset_left⟩
  · intro i j hij
    exact (hd i.property j.property (fun he => hij (Subtype.ext he))).mono
      (inter_subset_left.trans (hsub i)) (inter_subset_left.trans (hsub j))
  · intro i
    ext t
    constructor
    · rintro ⟨_,⟨_,h⟩,rfl⟩
      exact h
    · intro ht
      obtain ⟨x,hx,rfl⟩ := (hU t ht).2.2 i
      exact ⟨x,⟨hx,ht⟩,rfl⟩
  · intro x hx
    have h : x ∈ H := by
      by_contra h
      exact (hU _ hx).2.1 ⟨x,h,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact ⟨i,hi,hx⟩

/-- Distinct disks centered at branch values are disjoint, and all other
disks avoid the branch values. -/
theorem disk_cover (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) (hne : ∃ x y, π x ≠ π y)
    (hA : A.Preferred) (hB : B.Preferred) : Nonempty (DiskCover A B π) := by
  have hf := finite_branch_values hπ hne
  obtain ⟨V,hV,hdis⟩ := hf.t2_separation
  have hw (s : S) : V s ∩ (curveBranchValues π \ {s})ᶜ ∈ 𝓝 s :=
    inter_mem ((hV s).2.mem_nhds (hV s).1)
      ((show (curveBranchValues π \ {s}).Finite from hf.sdiff).isClosed.isOpen_compl.mem_nhds (by simp))
  choose U hu hs hg D hi using fun s => local_sheets hπ hne hA hB s (hw s)
  refine ⟨⟨U,hu,hg,D,hi,?_,?_⟩⟩
  · intro s t ht ht'
    by_contra he
    exact (hs s ht').2 ⟨ht,he⟩
  · intro s h t h' he
    exact (hdis h h' he).mono ((hs s).trans inter_subset_left) ((hs t).trans inter_subset_left)

end NonlinearBKNMorphism.Subexamples.MultiSection.Euler
