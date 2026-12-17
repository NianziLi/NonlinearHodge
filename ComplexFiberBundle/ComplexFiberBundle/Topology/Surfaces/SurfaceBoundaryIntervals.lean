import ComplexFiberBundle.Topology.Surfaces.SurfaceFiniteDiskPartition

noncomputable section
open Set Metric Filter
open scoped Manifold Topology
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S : Type*} [TopologicalSpace S] {V E E' U : Set S}

/-- A closed embedded interval, meeting the vertex set exactly at its two endpoints. -/
def SurfaceEdge (V E : Set S) : Prop :=
  ∃ (f : ℝ → S) (a b : ℝ), a < b ∧ ContinuousOn f (Icc a b) ∧
    InjOn f (Icc a b) ∧ E = f '' Icc a b ∧ E \ V = f '' Ioo a b ∧ f a ∈ V ∧ f b ∈ V

namespace SurfaceEdge

lemma compact (h : SurfaceEdge V E) : IsCompact E := by
  obtain ⟨f,a,b,_,hc,_,rfl,_⟩ := h
  exact isCompact_Icc.image_of_continuousOn hc

lemma nonempty (h : SurfaceEdge V E) : (E \ V).Nonempty := by
  obtain ⟨f,a,b,hab,_,_,_,he,_⟩ := h
  rw [he]
  exact (nonempty_Ioo.mpr hab).image f

lemma connected (h : SurfaceEdge V E) : IsPreconnected (E \ V) := by
  obtain ⟨f,a,b,_,hc,_,_,he,_⟩ := h
  rw [he]
  exact isPreconnected_Ioo.image f (hc.mono Ioo_subset_Icc_self)

lemma closure_eq [T2Space S] (h : SurfaceEdge V E) : closure (E \ V) = E := by
  apply Subset.antisymm (closure_minimal sdiff_subset h.compact.isClosed)
  obtain ⟨f,a,b,hab,hc,_,ee,he,_⟩ := h
  rw [he,ee]
  have k : ContinuousOn f (closure (Ioo a b)) := by rw [closure_Ioo hab.ne]; exact hc
  have hi := k.image_closure
  rwa [closure_Ioo hab.ne] at hi

lemma in_coordinate (h : SurfaceEdge V E) (he : E ⊆ U) {g : S → ℝ}
    (hc : ContinuousOn g U) (hi : InjOn g U) :
    ∃ a b, Gap (g '' (U ∩ V)) a b ∧ g '' E = Icc a b ∧ g '' (E \ V) = Ioo a b := by
  obtain ⟨f,a,b,hab,hf,hj,ee,ei,ea,eb⟩ := h
  have hm : MapsTo f (Icc a b) U := fun _ ht => he (ee.symm ▸ mem_image_of_mem f ht)
  have hu := hc.comp hf hm
  have hv := hi.comp hj hm
  have hm₁ := hm (left_mem_Icc.mpr hab.le)
  have hm₂ := hm (right_mem_Icc.mpr hab.le)
  have clean (x y : ℝ) (hxy : g '' (E \ V) = Ioo x y) :
      ∀ t ∈ g '' (U ∩ V), t ≤ x ∨ y ≤ t := by
    rintro _ ⟨s,hs,rfl⟩
    by_contra! bad
    obtain ⟨z,hz,h₁⟩ := show g s ∈ g '' (E \ V) by rw [hxy]; exact bad
    exact hz.2 (hi (he hz.1) hs.1 h₁ ▸ hs.2)
  rcases hu.strictMonoOn_of_injOn_Icc' hab.le hv with h|h
  · have e : g '' (E \ V) = Ioo (g (f a)) (g (f b)) := by
      rw [ei,image_image]
      exact hu.image_Ioo_of_strictMonoOn hab.le h
    refine ⟨_,_,⟨⟨f a,⟨hm₁,ea⟩,rfl⟩,⟨f b,⟨hm₂,eb⟩,rfl⟩,
      h (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab,clean _ _ e⟩,?_,e⟩
    rw [ee,image_image]
    exact hu.image_Icc_of_monotoneOn hab.le h.monotoneOn
  · have e : g '' (E \ V) = Ioo (g (f b)) (g (f a)) := by
      rw [ei,image_image]
      exact hu.image_Ioo_of_strictAntiOn hab.le h
    refine ⟨_,_,⟨⟨f b,⟨hm₂,eb⟩,rfl⟩,⟨f a,⟨hm₁,ea⟩,rfl⟩,
      h (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab,clean _ _ e⟩,?_,e⟩
    rw [ee,image_image]
    exact hu.image_Icc_of_antitoneOn hab.le h.antitoneOn

theorem eq_of_coord (h : SurfaceEdge V E) (k : SurfaceEdge V E')
    {x : S} (hx : x ∈ E \ V) (hx' : x ∈ E') (he : E ⊆ U) (he' : E' ⊆ U)
    {g : S → ℝ} (hc : ContinuousOn g U) (hi : InjOn g U) : E = E' := by
  obtain ⟨a,b,ha,hb,hd⟩ := h.in_coordinate he hc hi
  obtain ⟨c,d,ha',hb',_⟩ := k.in_coordinate he' hc hi
  obtain ⟨rfl,rfl⟩ := ha.eq ha' (t := g x) (hd ▸ mem_image_of_mem g hx)
    (hb' ▸ mem_image_of_mem g hx')
  exact (hi.image_eq_image_iff he he').mp (hb.trans hb'.symm)

end SurfaceEdge

def edgeCuts (V : Set S) (f : ℝ → S) : Set ℝ := Icc 0 1 ∩ f ⁻¹' V

def subedges (V : Set S) (f : ℝ → S) : Set (Set S) :=
  {e | ∃ a b, Gap (edgeCuts V f) a b ∧ e = f '' Icc a b}

variable {f : ℝ → S}

omit [TopologicalSpace S] in
lemma edgeCuts_finite (hv : V.Finite) (hi : InjOn f (Icc 0 1)) :
    (edgeCuts V f).Finite :=
  hv.of_injOn (f := f) (fun _ hx => hx.2) (hi.mono inter_subset_left)

omit [TopologicalSpace S] in
lemma subedges_finite (hv : V.Finite) (hi : InjOn f (Icc 0 1)) :
    (subedges V f).Finite := by
  have h := edgeCuts_finite hv hi
  apply ((h.prod h).image (fun p => f '' Icc p.1 p.2)).subset
  rintro _ ⟨a,b,hg,rfl⟩
  exact ⟨(a,b),⟨hg.left,hg.right⟩,rfl⟩

omit [TopologicalSpace S] in
lemma Gap.within_side {a b : ℝ} (h : Gap (edgeCuts V f) a b) :
    Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc h.left.1.1 h.right.1.2

omit [TopologicalSpace S] in
lemma Gap.subedge_inner {a b : ℝ} (h : Gap (edgeCuts V f) a b) :
    (f '' Icc a b) \ V = f '' Ioo a b := by
  ext x
  constructor
  · rintro ⟨⟨s,hs,rfl⟩,hn⟩
    exact ⟨s,⟨hs.1.lt_of_ne (by rintro rfl; exact hn h.left.2),
      hs.2.lt_of_ne (by rintro rfl; exact hn h.right.2)⟩,rfl⟩
  · rintro ⟨s,hs,rfl⟩
    refine ⟨⟨s,Ioo_subset_Icc_self hs,rfl⟩,fun hv => ?_⟩
    exact (h.clean s ⟨h.within_side (Ioo_subset_Icc_self hs),hv⟩).elim
      (not_le.mpr hs.1) (not_le.mpr hs.2)

lemma subedges_valid (hc : ContinuousOn f (Icc 0 1)) (hi : InjOn f (Icc 0 1))
    (he : E ∈ subedges V f) : SurfaceEdge V E := by
  obtain ⟨a,b,h,rfl⟩ := he
  exact ⟨f,a,b,h.lt,hc.mono h.within_side,hi.mono h.within_side,rfl,
    h.subedge_inner,h.left.2,h.right.2⟩

omit [TopologicalSpace S] in
lemma subedges_cover (hv : V.Finite) (hi : InjOn f (Icc 0 1))
    (h0 : f 0 ∈ V) (h1 : f 1 ∈ V) :
    f '' Icc 0 1 = ⋃ E ∈ subedges V f, E := by
  ext x
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨a,b,hg,ht⟩ := gap_full (edgeCuts_finite hv hi) zero_lt_one
      ⟨left_mem_Icc.mpr zero_le_one,h0⟩ ⟨right_mem_Icc.mpr zero_le_one,h1⟩ hs
    exact mem_iUnion₂.mpr ⟨_,⟨a,b,hg,rfl⟩,_,ht,rfl⟩
  · intro hx
    obtain ⟨_,⟨a,b,hg,rfl⟩,hs⟩ := mem_iUnion₂.mp hx
    exact image_mono hg.within_side hs

omit [TopologicalSpace S] in
theorem subedges_parameter_unique {a b c d : ℝ} (hi : InjOn f (Icc 0 1))
    (h : Gap (edgeCuts V f) a b) (k : Gap (edgeCuts V f) c d)
    (he : f '' Icc a b = f '' Icc c d) : a = c ∧ b = d := by
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr h.lt
  obtain ⟨s,hs,e⟩ := (show f t ∈ f '' Icc c d by
    rw [← he]
    exact mem_image_of_mem _ (Ioo_subset_Icc_self ht))
  exact h.eq k ht (hi (k.within_side hs) (h.within_side (Ioo_subset_Icc_self ht)) e ▸ hs)

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
