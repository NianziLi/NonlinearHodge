import ComplexFiberBundle.Topology.Surfaces.SurfaceFiniteDiskPartition

noncomputable section

open Set Filter
open scoped Topology Manifold
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {f : ℝ → ℂ}

/-- On a vertical edge, first cut at the at most one intersection with
each moving branch. For a vertical branch, cut instead at the extreme
heights of its body along the edge. The intermediate value theorem
handles coincidences over an interval, including either orientation. -/
private theorem vertical_branch_cuts
    (hf : ContinuousOn f (Icc 0 1)) (hi : InjOn f (Icc 0 1))
    (hv : ∀ t ∈ Icc 0 1, (f t).re = (f 0).re) {p : Branch} (hp : p.Regular) :
    ∃ C : Set ℝ, C.Finite ∧
      ∀ a b, Icc a b ⊆ Icc (0 : ℝ) 1 → Disjoint (Ioo a b) C →
        ∀ s ∈ Ioo a b, f s ∈ p.body → ∀ t ∈ Ioo a b, f t ∈ p.body := by
  rcases hp.projection with hm | ⟨k,hk⟩
  · have hu : InjOn p.abscissa (Icc p.a p.b) :=
      hm.elim StrictMonoOn.injOn StrictAntiOn.injOn
    let C := {t ∈ Icc (0 : ℝ) 1 | f t ∈ p.body}
    refine ⟨C,Set.Subsingleton.finite ?_,?_⟩
    · rintro s ⟨hs,u,hu',eus⟩ t ⟨ht,v,hv',evt⟩
      have he : u = v := hu hu' hv' (by
        unfold Branch.abscissa
        rw [eus,evt,hv s hs,hv t ht])
      exact hi hs ht (eus.symm.trans ((congrArg p.path he).trans evt))
    · intro a b hab hd s hs he
      exact (Set.disjoint_left.mp hd hs ⟨hab (Ioo_subset_Icc_self hs),he⟩).elim
  · let g := fun t : ℝ => (p.path t).im
    have hg : ContinuousOn g (Icc p.a p.b) :=
      Complex.continuous_im.comp_continuousOn hp.analytic.continuousOn
    have hne := Set.nonempty_Icc.mpr hp.lt.le
    obtain ⟨u,hu,hlo⟩ := isCompact_Icc.exists_isMinOn hne hg
    obtain ⟨v,hv',hhi⟩ := isCompact_Icc.exists_isMaxOn hne hg
    let r := fun t : ℝ => (f t).im
    let level := fun c : ℝ => {t ∈ Icc (0 : ℝ) 1 | r t = c}
    have hlevel (c : ℝ) : (level c).Finite := by
      apply Set.Subsingleton.finite
      rintro s ⟨hs,he⟩ t ⟨ht,he'⟩
      exact hi hs ht (Complex.ext ((hv s hs).trans (hv t ht).symm) (he.trans he'.symm))
    refine ⟨level (g u) ∪ level (g v),(hlevel _).union (hlevel _),?_⟩
    rintro a b hab hd s hs ⟨z,hz,ez⟩ t ht
    have hs' := hab (Ioo_subset_Icc_self hs)
    have ht' := hab (Ioo_subset_Icc_self ht)
    have hs₀ : g z = r s := congrArg Complex.im ez
    have hr : ContinuousOn r (Ioo a b) :=
      Complex.continuous_im.comp_continuousOn (hf.mono (Ioo_subset_Icc_self.trans hab))
    have ht₀ : r t ∈ Icc (g u) (g v) := by
      constructor
      · by_contra! hn
        have hl : g u ≤ r s := (hlo hz).trans_eq hs₀
        obtain ⟨w,hw,hew⟩ := isPreconnected_Ioo.intermediate_value ht hs hr ⟨hn.le,hl⟩
        exact Set.disjoint_left.mp hd hw (Or.inl ⟨hab (Ioo_subset_Icc_self hw),hew⟩)
      · by_contra! hn
        have hl : r s ≤ g v := hs₀.symm.trans_le (hhi hz)
        obtain ⟨w,hw,hew⟩ := isPreconnected_Ioo.intermediate_value hs ht hr ⟨hl,hn.le⟩
        exact Set.disjoint_left.mp hd hw (Or.inr ⟨hab (Ioo_subset_Icc_self hw),hew⟩)
    obtain ⟨w,hw,hew⟩ := isPreconnected_Icc.intermediate_value hu hv' hg ht₀
    refine ⟨w,hw,Complex.ext ?_ hew⟩
    have he : p.abscissa w = p.abscissa z := (hk w hw).trans (hk z hz).symm
    unfold Branch.abscissa at he
    rw [he,ez,hv s hs',hv t ht']

/-- A simple vertical segment has finitely many cuts on whose open
gaps membership in the full trace is constant. -/
theorem verticalCuts {K : Set ℂ} {B : Set Branch} (h : CutTrace K B)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hi : InjOn f (Icc 0 1))
    (hv : ∀ t ∈ Icc 0 1, (f t).re = (f 0).re) :
    ∃ C : Set ℝ, C.Finite ∧
      ∀ a b, Icc a b ⊆ Icc (0 : ℝ) 1 → Disjoint (Ioo a b) C →
        ((∀ s ∈ Ioo a b, f s ∈ K) ∨ (∀ s ∈ Ioo a b, f s ∉ K)) := by
  let _ : Finite B := h.finite.to_subtype
  choose C hC hc using fun p : B =>
    vertical_branch_cuts hf hi hv (h.regular p.val p.property)
  refine ⟨⋃ p : B, C p, Set.finite_iUnion hC,?_⟩
  intro a b hab hd
  by_cases hex : ∃ s ∈ Ioo a b, f s ∈ K
  · obtain ⟨s,hs,he⟩ := hex
    rw [h.cover] at he
    obtain ⟨p,hp,hb⟩ := mem_iUnion₂.mp he
    let i : B := ⟨p,hp⟩
    have hi' := hd.mono_right (subset_iUnion C i)
    left
    intro t ht
    rw [h.cover]
    exact mem_iUnion₂.mpr ⟨p,hp,hc i a b hab hi' s hs hb t ht⟩
  · exact Or.inr (fun s hs he => hex ⟨s,hs,he⟩)

/-- The same cut criterion for the global skeleton as seen inside a
disk of a general finite cover. -/
theorem disk_verticalCuts {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [T2Space S] [IsManifold 𝓘(ℂ,ℂ) ⊤ S] {F : Set (Disk S)} (h : General F)
    {A : Disk S} (ha : A ∈ F) {f : ℝ → S} (hf : ContinuousOn f (Icc 0 1))
    (hi : InjOn f (Icc 0 1)) (hm : MapsTo f (Icc 0 1) A.carrier)
    (hv : ∀ t ∈ Icc 0 1, (A.coord (f t)).re = (A.coord (f 0)).re) :
    ∃ C : Set ℝ, C.Finite ∧
      ∀ a b, Icc a b ⊆ Icc (0 : ℝ) 1 → Disjoint (Ioo a b) C →
        ((∀ s ∈ Ioo a b, f s ∈ skeleton F) ∨ (∀ s ∈ Ioo a b, f s ∉ skeleton F)) := by
  obtain ⟨B,hB⟩ := trace_branches h ha
  have hm' : MapsTo f (Icc 0 1) A.coord.source := fun _ ht => (hm ht).1
  have hc := A.coord.continuousOn.comp hf hm'
  have hi' : InjOn (A.coord ∘ f) (Icc 0 1) :=
    fun _ ht _ hu he => hi ht hu (A.coord.injOn (hm' ht) (hm' hu) he)
  have he (t : ℝ) (ht : t ∈ Icc 0 1) :
      (A.coord ∘ f) t ∈ traceIn A F ↔ f t ∈ skeleton F := by
    constructor
    · rintro ⟨x,⟨hx,hx'⟩,eq⟩
      exact (A.coord.injOn hx.1 (hm' ht) eq) ▸ hx'
    · exact fun hp => ⟨f t,⟨hm ht,hp⟩,rfl⟩
  obtain ⟨C,hC,hc'⟩ := verticalCuts hB hc hi' hv
  refine ⟨C,hC,?_⟩
  intro a b hab hd
  rcases hc' a b hab hd with h₁|h₂
  · exact Or.inl fun s hs => (he s (hab (Ioo_subset_Icc_self hs))).mp (h₁ s hs)
  · exact Or.inr fun s hs => mt (he s (hab (Ioo_subset_Icc_self hs))).mpr (h₂ s hs)

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
